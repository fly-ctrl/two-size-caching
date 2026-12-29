import Twin.RaysCopies

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

open Capsule.CNF
namespace Make
variable {s : Spec} {v : ℕ} (G : Source v)

def entry : Triple (2*mass G) := fun j => pair (Key.base G,decide (j≠2))
def formula : Formula (2*mass G) :=
  ⟨(Key.homogeneous G).neg,entry G :: (Key.homogeneous G).pos⟩

theorem front : begins (formula G) := Key.frontier G
theorem extra : Swap.extra (formula G) := ⟨_,_,rfl,rfl,rfl⟩

theorem same (x) : (formula G).sat x ↔ (Key.homogeneous G).sat x := by
  constructor
  · exact fun h => ⟨h.1,fun i a => h.2 i (.tail _ a)⟩
  intro h
  refine ⟨h.1,?_⟩
  intro i a
  rcases List.mem_cons.mp a with rfl|b
  · obtain ⟨j,m⟩ := h.2 (edge (Key.base G)) (List.mem_append_left _
      (List.mem_ofFn.mpr ⟨_,rfl⟩))
    simp only [edge] at m
    by_cases p : j=0
    · exact ⟨0,by rw [decide_eq_true p] at m;exact m⟩
    rw [decide_eq_false p] at m
    exact ⟨2,m⟩
  exact h.2 _ b

theorem source : (∃ x,sat G x) ↔ signedOff (formula G) := by
  rw [Key.reduction,signedOff]
  exact exists_congr (fun y => and_congr_left' (same G y).symm)

theorem easy (s : Spec) :
    ∃ y,(repeatAll s (formula G)).sat y ∧ Swap.on y := by
  have p := (Key.relabel G (fun _ => true)).mpr (ok_rest G)
  refine ⟨_,duplicate s ((same G _).mpr (lift p)),?_⟩
  intro i a
  rw [Key.zero G i a,fill_at]
  rfl

end Make

end

end Twin.Rays
