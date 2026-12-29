import Twin.SeamPool

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {N : Net} {s : Spec} {T C : ℕ} {p q : N.Pick}
variable {i j d e W n : ℕ} {x y : Fin T → ℕ}
variable {t U V D B l m h : ℕ}
variable {z : ℕ} {a : Fin i → ℕ} {b : Fin m → ℕ} {c : Fin j → ℕ} {o : Fin h → ℕ}

theorem slide (z : ℕ) (q : Apart U d V e) : Apart (z+U) d (z+V) e := by
  unfold Apart at *
  omega

theorem blend_pair (x : ∀ k,InCell z d (a k))
    (g : ∀ k r,k≠r → Apart (a k) d (a r) d) (h : ∀ k r,k≠r → Apart (b k) d (b r) d)
    (l : U=i+m) (k r : Fin U) (ne : k≠r) :
    Apart (blend z i a b l k) d (blend z i a b l r) d := by
  unfold blend
  split_ifs with u v w
  · exact g _ _ fun f => ne (Fin.ext (congrArg (@Fin.val i) f))
  · exact .inl ((x _).2.trans (Nat.le_add_right ..))
  · exact .inr ((x _).2.trans (Nat.le_add_right ..))
  apply slide
  apply h
  intro eq
  have f : k.val-i=r.val-i := congrArg (@Fin.val m) eq
  exact ne (Fin.ext (by omega))

theorem blend_cross (x : ∀ k,InCell z d (a k)) (y : ∀ k,InCell z e (c k))
    (g : ∀ k r,Apart (a k) d (c r) e) (f : ∀ k r,Apart (b k) d (o r) e)
    (l : U=i+m) (q : V=j+h) (k r) :
    Apart (blend z i a b l k) d (blend z j c o q r) e := by
  unfold blend
  split_ifs
  · exact g _ _
  · exact .inl ((x _).2.trans (Nat.le_add_right ..))
  · exact .inr ((y _).2.trans (Nat.le_add_right ..))
  exact slide z (f _ _)

theorem splitPool (g : s.L∣W) (q : s.L∣z) (l : z≤W)
    (a : s.a*i+s.b*j≤z) (b : s.a*(U-i)+s.b*(V-j)≤W-z) (r : i≤U) (u : j≤V) :
    ∃ x y,Pool s W z i j U V x y := by
  obtain ⟨f,k,e⟩ := plain q a (i:=0) (l:=0) (Nat.zero_le _) (Nat.zero_le _) 0
  obtain ⟨v,w,m⟩ := plain (Nat.dvd_sub g q) b (i:=0) (l:=0) (Nat.zero_le _) (Nat.zero_le _) 0
  have d := (Nat.add_sub_of_le r).symm
  have t := (Nat.add_sub_of_le u).symm
  exact ⟨blend z i f v d,blend z j k w t,blend_cross e.acell e.bcell e.lr m.lr d t,
    blend_pair e.acell e.ll m.ll d,blend_pair e.bcell e.rr m.rr t,
    blend_cell q (.inl rfl) l e.acell m.acell d,blend_cell q (.inr rfl) l e.bcell m.bcell t,
    blend_late _ d,blend_late _ t⟩

end
end Twin.Seam

