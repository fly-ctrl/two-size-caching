import Twin.RaysTransfer

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

variable {s : Spec} {v : ℕ} {F : Formula v} {σ : Bool} {x : Bits v}

theorem starts (s : Spec) (e : Triple v) (es) : ∃ w,copies s (e::es)=e::w := by
  have m : s.a=s.a-1+1 := by have := s.ha;omega
  unfold copies
  rw [List.flatMap_cons,m,List.replicate_succ,List.cons_append]
  exact ⟨_,rfl⟩

theorem keep (s : Spec) {es : List (Triple v)} (a : ∀ e∈es,hit σ x e) :
    ∀ e∈copies s es,hit σ x e := by
  intro e h
  obtain ⟨u,b,c⟩ := List.mem_flatMap.mp h
  have z := List.mem_replicate.mp c
  exact z.2.symm ▸ a u b

theorem duplicate (s : Spec) (a : F.sat x) : (repeatAll s F).sat x :=
  ⟨keep s a.1,keep s a.2⟩

theorem again (s : Spec) (a : begins F) : begins (repeatAll s F) := by
  obtain ⟨e,es,h,g⟩ := a
  obtain ⟨w,c⟩ := starts s e es
  exact ⟨e,w,by rw [repeatAll,h];exact c,g⟩

theorem second (s : Spec) (a : Swap.extra F) : Swap.extra (repeatAll s F) := by
  obtain ⟨e,es,h,g⟩ := a
  obtain ⟨w,c⟩ := starts s e es
  exact ⟨e,w,by rw [repeatAll,h];exact c,g⟩

end

end Twin.Rays
