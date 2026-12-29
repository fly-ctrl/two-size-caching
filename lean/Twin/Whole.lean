import Twin.FarVertex

namespace Twin.Echo
open Line
variable {I : Type} [Fintype I] {d R C Z : ℕ} {L : Line I} {s : Spec}
variable (p : Id I d R → Bool)

def paid (s : Spec) (e : I × Bool) (j : Fin R) :=
  ∑ i : Fin d, if p (.inr (e,j,i)) then s.cb else 0

def lost (s : Spec) (e : I × Bool) (j : Fin R) :=
  ∑ i : Fin d, if p (.inr (e,j,i)) then 0 else s.cb

def missing (s : Spec) (e : I × Bool) := ∑ j, lost p s e j

def extra (s : Spec) :=
  ∑ i, (missing p s (i,false)+missing p s (i,true))

theorem balances (s : Spec) (L : Line I) :
    (line d R L s).value s p + extra p s =
      L.value s (p ∘ Sum.inl) + totalFee s I d R := by
  let g := fun e : I × Bool => ∑ j, paid p s e j
  have eq (e : I × Bool) : g e + missing p s e = R*(d*s.cb) := by
    unfold g missing
    rw [← Finset.sum_add_distrib]
    have t (j : Fin R) : paid p s e j + lost p s e j = d*s.cb := by
      unfold paid lost
      rw [← Finset.sum_add_distrib]
      have k (i : Fin d) : (if p (.inr (e,j,i)) then s.cb else 0) +
          (if p (.inr (e,j,i)) then 0 else s.cb) = s.cb := by split <;> omega
      simp [k]
    simp [t]
  have first : (line d R L s).value s p = L.value s (p ∘ Sum.inl) +
      ∑ i, (g (i,false)+g (i,true)) := by
    rw [Line.value,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_bool,add_comm]
    simp only [line,Sum.elim_inr,s.fee_b,g,paid,Fintype.sum_prod_type]
  rw [first,add_assoc,extra,← Finset.sum_add_distrib]
  congr 1
  have u (i : I) : g (i,false)+g (i,true)+(missing p s (i,false)+missing p s (i,true)) =
      2*(R*(d*s.cb)) := by have := eq (i,false); have := eq (i,true); omega
  simp only [u,Finset.sum_const,Finset.card_univ,smul_eq_mul,totalFee,Line.length,mul_assoc]

def addAll (d R : ℕ) (u : I → Bool) : Id I d R → Bool := Sum.elim u (fun _ => true)

theorem take_all (s : Spec) (L : Line I) (d R : ℕ) (u : I → Bool) :
    (line d R L s).value s (addAll d R u) = L.value s u + totalFee s I d R := by
  have h := balances (addAll d R u) s L
  have e : extra (addAll d R u) s = 0 := by simp [extra,missing,lost,addAll]
  rw [e,add_zero] at h
  exact h

variable {p} (a : L.Word s) {f : Bool}
include a

theorem raise (f : Bool) (d R : ℕ) (hd : 0 < d) {u} (q : L.Fits u C) :
    (line d R L s).Possible f (addAll d R u) (width s d C) := by
  have e : (line d R L s).units (addAll d R u) = together s d R (L.units u) := by
    funext i
    cases i with
    | inl => rfl
    | inr => rfl
  apply (word d R a).feasible.mp
  rw [e]
  exact lift a d R f hd ((L.binary _).mpr q)

theorem charged (hd : 0 < d) (h : (line d R L s).Possible f p (width s d C))
    (i : I) (v : C < L.useAt (p ∘ Sum.inl) (L.l i)) :
    R*s.cb ≤ missing p s (i,false) := by
  have o := rooms a _ hd ((word d R a).feasible.mpr h)
  have le (j : Fin R) : s.cb ≤ lost p s (i,false) j := by
    have no : ¬∀ k : Fin d, p (.inr ((i,false),j,k)) = true := by
      intro z
      let y := (line d R L s).units p
      have eq : amount y (i,false) j = (d:ℝ)*s.b := by
        simp [amount,y,units,line,z]
      have e : L.cut (y ∘ Sum.inl) (L.l i) = (L.useAt (p ∘ Sum.inl) (L.l i):ℝ) := by
        rw [cut,useAt,Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro g _
        change (if _ then L.units (p ∘ Sum.inl) g else 0) = _
        unfold units
        split_ifs <;> simp
      have b : L.cut (y ∘ Sum.inl) (L.l i) + amount y (i,false) j ≤ (width s d C:ℝ) :=
        o.2.2 (i,false) j
      rw [eq,e,width,Nat.cast_add,Nat.cast_mul,add_le_add_iff_right,Nat.cast_le] at b
      exact v.not_ge b
    obtain ⟨k,y⟩ := not_forall.mp no
    unfold lost
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    simp [y]
  simpa [missing] using (Finset.sum_le_sum (s:=Finset.univ) fun j _ => le j)

end Twin.Echo
