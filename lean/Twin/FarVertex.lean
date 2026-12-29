import Twin.CoverLoss

namespace Twin.Echo
open Line
noncomputable section
variable {I : Type} [Fintype I] {d R C Z : ℕ} {L : Line I} {s : Spec}
variable (a : L.Word s) {f : Bool}

theorem total_bound {q : I → ℝ} (h : ∀ i, q i ≤ 2*↑(R*(d*s.cb):ℕ)) :
    ∑ i, q i ≤ (totalFee s I d R:ℝ) := by
  have g := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc] at g
  rw [totalFee,Line.length,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact g

include a

theorem repaired {x : Id I d R → ℝ} (hd : 0 < d) (g : Enough s R)
    (h : (line d R L s).relax f (width s d C) x) :
    let z := L.clip C (x ∘ Sum.inl)
    L.LP C z ∧ (line d R L s).profit s x ≤ L.profit s z + totalFee s I d R := by
  have r := rooms a x hd h
  refine ⟨L.clip_lp _ r.1,?_⟩
  have u := total_bound (fun i => reimburse g r a i)
  rw [Finset.sum_add_distrib] at u
  rw [decompose,payment _ _ L C,add_assoc]
  exact add_le_add_right u _

theorem lifted_vertex {z : I → ℝ} (f : Bool) (hd : 0 < d) (hr : 0 < R)
    (o : Vertex (L.LP C) z) :
    Vertex ((line d R L s).relax f (width s d C)) (together s d R z) := by
  refine ⟨lift a d R f hd o.1,?_⟩
  intro y u b c e
  have q := rooms a y hd b
  have w := rooms a u hd c
  have fixed (j) : y (.inr j) = (s.b:ℝ) ∧ u (.inr j) = (s.b:ℝ) := by
    have p : y (.inr j)+u (.inr j) = (s.b:ℝ)+s.b := e (.inr j)
    have i := (q.2.1 j).2
    have k := (w.2.1 j).2
    constructor <;> linarith
  have erase (x : Id I d R → ℝ) (p : ∀ j, x (.inr j) = (s.b:ℝ)) :
      together s d R (x ∘ Sum.inl) = x := by
    funext j
    cases j with
    | inl => rfl
    | inr j => exact (p j).symm
  have out (x : Id I d R → ℝ) (h : Rooms L s C x) (eq : ∀ j, x (.inr j) = (s.b:ℝ)) :
      L.LP C (x ∘ Sum.inl) := projection hr (by rw [erase x eq]; exact h) a
  have m := o.2 _ _ (out y q (fun j => (fixed j).1)) (out u w (fun j => (fixed j).2))
    (fun i => e (.inl i))
  exact (erase y (fun j => (fixed j).1)).symm.trans (congrArg (together s d R) m)

theorem optimal {z : I → ℝ} (f : Bool) (hd : 0 < d) (hr : 0 < R) (g : Enough s R)
    (h : L.opt s (L.LP C) Z z) :
    (line d R L s).opt s ((line d R L s).relax f (width s d C))
       (Z+totalFee s I d R) (together s d R z) := by
  refine ⟨lifted_vertex a f hd hr h.1,?_,?_⟩
  · rw [face,h.2.1,Nat.cast_add]
  · intro x b
    obtain ⟨i,u⟩ := repaired a hd g b
    rw [Nat.cast_add]
    exact u.trans (add_le_add_left (h.2.2 _ i) _)

end
end Twin.Echo
