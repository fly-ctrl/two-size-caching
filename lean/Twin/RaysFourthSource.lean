import Twin.RaysFourthClause

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

open Axis
variable {r : Bool} {v : ℕ}

open Capsule.CNF Make
variable (G : Source v) (A : Start.Setup s (2*CNF.mass G))

theorem negative (s : Spec) :
    let F := repeatAll s (formula G)
    ∃ y,F.sat y ∧ Swap.on y ∧ entry F y := by
  have p := (Key.relabel G (fun _ => true)).mpr (ok_rest G)
  refine ⟨_,duplicate s ((same G _).mpr (lift p)),?_,?_⟩
  · intro i a
    rw [Key.zero G i a,fill_at];rfl
  have q (m : ℕ) (h : 0<m) : ∃ x es, edges m=x::es ∧ (x 0).val=0 ∧
      fill (fun _ => true) (x 1)=false := by
    cases m with
    | zero => omega
    | succ m =>
      rw [edges,List.ofFn_succ]
      exact ⟨_,_,rfl,rfl,rfl⟩
  obtain ⟨e,es,f,u,k⟩ := q (CNF.mass G) (by unfold CNF.mass;omega)
  obtain ⟨w,l⟩ := starts s e es
  refine ⟨e,w,?_,u,k⟩
  change copies s (edges (CNF.mass G))=_
  rw [f,l]

theorem fourth (co : Nat.Coprime s.a s.b) (q : s.y<s.x) (m : D+s.ca=change s+s.cb) :
    plan (Make.path G A) s (cap G s) (price G A) D := by
  obtain ⟨y,h,o,w⟩ := negative G s
  obtain ⟨x,r,z⟩ := inside co q m h o w
  obtain ⟨p,a,c,b⟩ := z 0
  rw [zero_add] at c
  rw [term] at b
  have e : (body s (repeatAll s (formula G))).path.value s p+D=target s (repeatAll s (formula G)) :=
    Nat.eq_of_mul_eq_mul_right s.scale_pos b
  have d := from_house ((body s _).good 0) c.toStored
  obtain ⟨_,t,f⟩ := A.red
  have j := (A.joint _).physical t d _ f (fun i k =>
    (small_home c i k).trans (((first_limit s x (again s (Make.front G))).2 r).le.trans
      (Nat.le_add_right _ _)))
  refine ⟨_,_,j,?_⟩
  rw [Make.path,Start.Setup.file,wire,value_add,price,Start.Setup.height,optimum]
  exact (add_assoc _ _ _).trans (congrArg _ e)

end Border

end

end Twin.Rays
