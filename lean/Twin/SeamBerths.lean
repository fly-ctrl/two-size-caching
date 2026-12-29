import Twin.SeamBerth

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {N : Net} {s : Spec} {T C : ℕ} {p q : N.Pick}
variable {i j d e W n : ℕ} {x y : Fin T → ℕ}
variable {f : N.Id → ℕ} {u : ∀ t,Fin (x t) → ℕ} {v : ∀ t,Fin (y t) → ℕ}

theorem unionLayout (a : Layout N p T C d f)
    (b : ∀ t,Fitted N s p t.val C (if t.val+1=T then d else 0)
        i j (x t) (y t) f (u t) (v t)) :
    Layout (scheme N s i j x y) (selectAll p s i j x y) T C d
      (Sum.elim f (Sum.elim (lay x u) (lay y v))) := by
  refine ⟨?_,?_,?_⟩
  · rintro (k|k|k) h
    · exact a.cell k h
    · exact (b k.1).lcell k.2
    exact (b k.1).rcell k.2
  · have l {t} {k : Tickets x} {r : N.Id} (g : p r=true) (e : overlap N t r)
        (w : overlap (daily s.a i x) t k) :
        Apart (f r) (N.job r).d (lay x u k) s.a :=
      (b k.1).fl r k.2 g ((instant w).symm ▸ e)
    have z {t} {k : Tickets y} {r : N.Id} (g : p r=true) (e : overlap N t r)
        (w : overlap (daily s.b j y) t k) :
        Apart (f r) (N.job r).d (lay y v k) s.b :=
      (b k.1).fr r k.2 g ((instant w).symm ▸ e)
    rintro t (k|k|k) (r|r|r) h g m w o
    · exact a.free t k r (fun eq => h (congrArg Sum.inl eq)) g m w o
    · exact l (r:=k) (k:=r) (t:=t) g w o
    · exact z (r:=k) (k:=r) (t:=t) g w o
    · exact (l (r:=r) (k:=k) (t:=t) m o w).symm
    · exact dayApart (k:=k) (r:=r) (fun t => (b t).ll)
        (fun eq => h (congrArg (fun a => Sum.inr (Sum.inl a)) eq))
        ((instant (d:=s.a) (e:=i) (x:=x) (k:=k) (t:=t) w).trans
        (instant (d:=s.a) (e:=i) (x:=x) (k:=r) (t:=t) o).symm)
    · exact dayOther (k:=k) (r:=r) (fun t => (b t).lr)
        ((instant (d:=s.a) (e:=i) (x:=x) (k:=k) (t:=t) w).trans
        (instant (d:=s.b) (e:=j) (x:=y) (k:=r) (t:=t) o).symm)
    · exact (z (r:=r) (k:=k) (t:=t) m o w).symm
    · exact (dayOther (k:=r) (r:=k) (fun t => (b t).lr)
        ((instant (d:=s.a) (e:=i) (x:=x) (k:=r) (t:=t) o).trans
        (instant (d:=s.b) (e:=j) (x:=y) (k:=k) (t:=t) w).symm)).symm
    exact dayApart (k:=k) (r:=r) (fun t => (b t).rr)
      (fun eq => h (congrArg (fun a => Sum.inr (Sum.inr a)) eq))
      ((instant (d:=s.b) (e:=j) (x:=y) (k:=k) (t:=t) w).trans
      (instant (d:=s.b) (e:=j) (x:=y) (k:=r) (t:=t) o).symm)
  rintro (k|k|k) h t c
  · exact a.late k h t c
  · exact dayLate (fun z => (b z).llate) k t c
  exact dayLate (fun z => (b z).rlate) k t c

end
end Twin.Seam

