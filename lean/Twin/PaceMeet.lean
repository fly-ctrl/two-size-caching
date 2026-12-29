import Twin.PaceSlot

namespace Twin.Pace
open Finset Poly
noncomputable section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}
open Chain
variable {k v r : D → ℕ} {C : ∀ x, Chain (k x) (v x)}

namespace Source
variable (c : Source R C) (s : Spec) (u : Easy R r)
include c u

theorem cols : Easy R (fun x => columns s (k x) (v x) (r x)) :=
  ((num R 4).mul c.count).mul (u.succ.mul (larger c.edges.size (num _ s.m)))

theorem meet {t : D → ℕ} (a : Easy R t)
    {i j : ∀ x, Fin (columns s (k x) (v x) (r x))}
    (h : Easy R (fun x => (i x).val)) (l : Easy R (fun x => (j x).val)) :
    Fast R (fun x => ((C x).layout s (r x)).Meet (t x) (i x) (j x)) := by
  unfold Layout.Meet
  apply slot c.count
  intro T V p h₁ y py d f
  apply (h₁ c.edges.size).any
  intro W R' z h₂ w pw
  have r₂ := h₁.thenView h₂
  apply slot (r₂ c.count)
  intro J A g h₃ b pb e j'
  have r₃ := r₂.thenView h₃
  apply (r₃ c.edges.size).any
  intro K B q h₄ m pm
  have r₄ := r₃.thenView h₄
  have v₂ := h₃.thenView h₄
  have v₃ := h₂.thenView v₂
  have c₁ := place s (r₄ c.edges.size) (r₄ u) (r₄ a) (v₃ py) (v₂ pw) d f
  have c₂ := place s (r₄ c.edges.size) (r₄ u) (r₄ a) (h₄ pb) pm e j'
  have ok := c.pull r₄
  refine Fast.and ?_ (.and ?_ (.and ?_ (.and
    (ok.allow (r₄ a) (v₃ py) (h₄ pb) (v₂ pw) pm d f e j')
    (ok.allow (r₄ a) (h₄ pb) (v₃ py) pm (v₂ pw) e j' d f))))
  · exact (c₁.eq (r₄ h)).congr (fun _ => Fin.ext_iff.symm)
  · exact (c₂.eq (r₄ l)).congr (fun _ => Fin.ext_iff.symm)
  exact (((v₃ py).eq (h₄ pb)).and (test _ (d=e ∧ f=j'))).not.congr
    (fun _ => by simp [Fin.ext_iff,and_assoc])

theorem periods : Periods R
    (n:=fun x => columns s (k x) (v x) (r x)) (fun x => (C x).conflicts s (r x)) := by
  refine ⟨c.cols s u,?_⟩
  intro T V p h t a
  refine ⟨h (c.cols s u),?_⟩
  intro T' V' q w i j l e
  have g := h.thenView w
  exact ((c.pull g).meet s (g u) (w a) l e).not.congr
    (fun _ => by simp [conflicts,Layout.graph])

end Source

end
end Twin.Pace

