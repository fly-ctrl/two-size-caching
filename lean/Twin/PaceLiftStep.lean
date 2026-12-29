import Twin.PaceStep

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace Desk

namespace Machine
variable {M : Machine} {x : Seed} {c : Config} {e : ℕ → Panel x} {t : ℕ}

theorem next_point (a : M.Checks x e) (h : t<x.T) (v : points x c (e t)) :
    ∃ d, (d=c ∨ M.step x c d) ∧ points x d (e (t+1)) := by
  have u := M.identifies x t (a.1 t h.le ⟨0,x.many⟩)
    (c:=c) (congrArg Box.info (v _))
  let i : Fin x.K := ⟨x.group c.work,x.g_lt.mpr u.2⟩
  have z (j : Fin x.K) :
      M.link x j.val (record x c j.val) (e (t+1) j) := v j ▸ a.2.2 _ h j
  have same (j : Fin x.K) (d : j≠i) :
      (e (t+1) j).data=x.word c.mem j.val :=
    (z j).2 (fun k => d (Fin.ext k))
  have aux (d : Config) (p : (e (t+1) i).info=header x d)
      (m : (e (t+1) i).data=x.word d.mem i.val)
      (r : ∀ j : Fin x.K, j≠i → x.word d.mem j.val=x.word c.mem j.val) :
      points x d (e (t+1)) := by
    intro j
    have b : (e (t+1) j).data=x.word d.mem j.val := by
      by_cases q : j=i
      · exact q.symm ▸ m
      exact (same _ q).trans (r _ q).symm
    have y := (a.2.1 _ h j i).trans p
    exact (show e (t+1) j = ⟨(e (t+1) j).info,(e (t+1) j).data⟩ from rfl).trans
      (congrArg₂ Box.mk y b)
  rcases (z i).1 rfl with q|⟨r,w,old,ip,b,k,l⟩
  · exact ⟨c,Or.inl rfl,aux c (congrArg Box.info q) (congrArg Box.data q) (fun _ _ => rfl)⟩
  have n : (e (t+1) i).info=header x (c.perform r) := k.trans (after x c r)
  have m : c.mem c.work=r.bit := by
    change x.word c.mem (x.group c.work) / x.mask c.work % 2=r.bit.toNat at b
    rw [x.read] at b
    exact Bool.eq_iff_iff.mpr (by rw [←Bool.toNat_eq_one,b,Bool.toNat_eq_one])
  refine ⟨c.perform r,Or.inr ⟨r,w,old,ip,m,rfl,
    M.identifies x _ (a.1 _ h _) n⟩,aux _ n (l.trans (x.write _ _ _).symm) ?_⟩
  intro j d
  exact x.untouched (fun k => d (Fin.ext k)) _ _

end Machine

end Desk

end
end Twin.Pace
