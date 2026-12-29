import Twin.SeamRefill

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {N : Net} {s : Spec} {T C : ℕ} {p q : N.Pick}
variable {i j d e W n : ℕ} {x y : Fin T → ℕ}
variable {t U V D B l m h : ℕ}

theorem factor (d : ℕ) {k q : ℕ} (b : k<q) : d*k+d≤d*q := by
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ b

/-- Small copies go from left to right. Large copies use the reverse order. -/
theorem plain (g : s.L∣W) (e : s.a*U+s.b*V≤W) (a : l≤s.a*i) (b : l≤s.a*U) (j) :
    ∃ u v,Pool s W l i j U V u v := by
  let u (k : Fin U) := s.a*k.val
  let v (k : Fin V) := W-(s.b*k.val+s.b)
  have m (k : Fin U) : u k+s.a≤s.a*U := factor _ k.isLt
  have n (k : Fin V) : s.a*U≤v k ∧ v k+(s.b*k.val+s.b)=W := by
    have := factor s.b k.isLt
    unfold v
    omega
  have o (k r : Fin V) (h : k.val<r.val) : v r+s.b≤v k := by
    have := n k
    have := n r
    have := factor s.b h
    omega
  refine ⟨u,v,fun k r => Or.inl ((m k).trans (n r).1),?_,?_,?_,?_,?_,
    fun k _ => b.trans (n k).1⟩
  · intro k r ne
    simpa only [zero_add] using ordered_cells 0 s.a (i:=k.val) (j:=r.val)
      (fun q => ne (Fin.ext q))
  · intro k r ne
    exact (lt_or_gt_of_ne ne).symm.imp (fun h => o r k h) (fun h => o k r h)
  · intro k
    exact ⟨dvd_mul_right ..,(m k).trans (by omega)⟩
  · intro k
    have := n k
    exact ⟨Nat.dvd_sub (aligned (.inr rfl) g) (dvd_add (dvd_mul_right ..) (dvd_refl _)),by omega⟩
  exact fun k h => a.trans (Nat.mul_le_mul_left _ h)

def blend (z i : ℕ) {u r : ℕ} (a : Fin i → ℕ) (b : Fin r → ℕ)
    (h : u=i+r) (k : Fin u) :=
  if t : k.val<i then a ⟨_,t⟩ else z+b ⟨k.val-i,by omega⟩

variable {z : ℕ} {a : Fin i → ℕ} {b : Fin m → ℕ} {c : Fin j → ℕ} {o : Fin h → ℕ}

theorem blend_cell (g : s.L∣z) (q : s.size d) (l : z≤W)
    (x : ∀ k,InCell z d (a k)) (y : ∀ k,InCell (W-z) d (b k)) (e : U=i+m)
    (k) : InCell W d (blend z i a b e k) := by
  unfold blend
  split
  · rename_i h
    exact ⟨(x ⟨_,h⟩).1,(x ⟨_,h⟩).2.trans l⟩
  rename_i w
  have u := y ⟨k.val-i,by omega⟩
  refine ⟨dvd_add (aligned q g) u.1,?_⟩
  exact (add_assoc _ _ _).le.trans ((Nat.add_le_add_left u.2 z).trans (by omega))

theorem blend_late (z : ℕ) (e : U=i+m) (k : Fin U) (g : i≤k.val) :
    z≤blend z i a b e k := by
  unfold blend
  rw [dif_neg (not_lt.mpr g)]
  exact Nat.le_add_right ..

end
end Twin.Seam

