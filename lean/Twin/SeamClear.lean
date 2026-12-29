import Twin.SeamQuay

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {N : Net} {s : Spec} {T C : ℕ} {p q : N.Pick}

theorem byOrder {M : Net} {u v : M.Id × Bool}
    (h : (M.splitLine 3).atTime u ≤ (M.splitLine 3).atTime v) :
    M.tag 3 u ≤ M.tag 3 v := by
  exact le_of_not_gt fun e => (not_lt.mpr h) (Rank.lt (M.tag 3) M.num.events e)

theorem clear (a : Regular s N T p) (i : N.Id) (j : (rail s T).net.Id) (e)
    (x : atEvent ((deck N s T).splitLine 3) (keep s T p) e (.inl i))
    (y : atEvent ((deck N s T).splitLine 3) (keep s T p) e (.inr j)) : p i=true := by
  by_contra g
  have k : Sum.inl i=e.1 := x.resolve_right fun u => g u.2
  have v := between (deck_order a).word y
  have h := byOrder (M:=deck N s T) (u:=(.inr j,false)) v.1
  have b := byOrder (M:=deck N s T) (v:=(.inr j,true)) v.2
  rcases e with ⟨l,r⟩
  change _=l at k
  subst l
  let u := if r then 2*((N.job i).r*4+(N.job i).j) else 2*((N.job i).l*4+(N.job i).i)+1
  change 2*(j.1.val*4+3)+1 ≤ u at h
  change u ≤ 2*((j.1.val+1)*4+1) at b
  have := (a.long i g).2
  have := a.columns i
  cases r <;> simp only [u,Bool.false_eq_true,↓reduceIte] at h b <;> omega

theorem sameDay (a : Regular s N T p) {e} {i j : (rail s T).net.Id}
    (x : atEvent ((deck N s T).splitLine 3) (keep s T p) e (.inr i))
    (y : atEvent ((deck N s T).splitLine 3) (keep s T p) e (.inr j)) : i.1=j.1 := by
  have u : i.1.val<j.1.val+1 := rolling a x y
  have v : j.1.val<i.1.val+1 := rolling a y x
  exact Fin.ext (by omega)

theorem clash (a : Regular s N T p) {e} {i j : N.Id}
    (x : atEvent ((deck N s T).splitLine 3) (keep s T p) e (.inl i))
    (y : atEvent ((deck N s T).splitLine 3) (keep s T p) e (.inl j)) :
    ∃ t,overlap N t i ∧ overlap N t j := by
  have u : (N.job i).l<(N.job j).r := rolling a x y
  have v : (N.job j).l<(N.job i).r := rolling a y x
  have := a.order.bounds i
  have := a.order.bounds j
  exact ⟨max (N.job i).l (N.job j).l,by unfold overlap;omega⟩

theorem ordered_cells {i j : ℕ} (b d : ℕ) (h : i≠j) :
    Apart (b+d*i) d (b+d*j) d := by
  have u {k l : ℕ} (a : k<l) : b+d*k+d≤b+d*l := by
    rw [add_assoc,← Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left d a) b
  exact (lt_or_gt_of_ne h).imp (fun h => u h) (fun h => u h)

theorem aligned {d} (a : s.size d) (b : s.L∣C) : d∣C :=
  dvd_trans (by rcases a with rfl|rfl;exact Nat.dvd_lcm_left _ _;exact Nat.dvd_lcm_right _ _) b

end
end Twin.Seam
