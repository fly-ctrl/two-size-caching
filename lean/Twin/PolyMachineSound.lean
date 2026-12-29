import Twin.PolyConfig

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace TM

variable {M : Machine} {x : Data} {T : ℕ} {w : ℕ → ℕ}

theorem query.step (a : query M x T w) (t : ℕ) (b : t<T) :
    M.step (rebuild w (width x T) t) (rebuild w (width x T) (t+1)) := by
  let N := width x T
  have h : TM.head w N t<N := (a.head t b.le).trans_lt (b.trans (wide x T))
  have e := ((local_iff _ _ _ _ _ _ _).mp (a t b.le _ h)).2.2 b
  refine ⟨write w N t,dir w N t,?_,e.2.2.1,?_⟩
  · change M.permit _ (if TM.head w N t<N then symbol w N t (TM.head w N t) else 0) _ _ _
    rw [if_pos h,e.1 rfl]
    exact e.2.1
  intro i
  by_cases g : i<N
  · have k := ((local_iff _ _ _ _ _ _ _).mp (a t b.le i g)).2.2 b
    simp only [rebuild,if_pos (show i<width x T from g)]
    exact k.2.2.2
  have u : i≠TM.head w N t := fun r => g (r.symm ▸ h)
  simp only [rebuild,if_neg (show ¬ i<width x T from g),
    if_neg (show i≠TM.head w (width x T) t from u)]

theorem query.sound (a : query M x T w) : M.accepts x T :=
  ⟨rebuild w (width x T),a.start,a.step,a.done⟩

end TM

end
end Twin.Poly

