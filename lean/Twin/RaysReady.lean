import Twin.RaysReach

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Swap
variable {s : Spec} {v : ℕ} {x y : Bits v} {i : Fin v} {p : Fin 3} {σ : Bool}
    {e : Triple v} {U : Panel v}

variable {F : Formula v}
def extra (F : Formula v) := ∃ e es,F.pos=e::es ∧ (e 0).val=0 ∧ e 1=e 0
def on (y : Bits v) := ∀ i : Fin v,i.val=0 → y i=true

theorem route (co : Nat.Coprime s.a s.b) (ne : s.x≠s.y)
    (l : begins F) (k : extra F) (u : F.sat y)
    (o : off x) (t : on y) (g : ∀ i,i.val≠0 → x i=y i) :
    Reach s x (suffix s F) := by
  have w (j : Fin v) (h : j.val=0) : Flip x y j :=
    ⟨h,o j h,t j h,fun i v => g i (by omega)⟩
  rcases lt_or_gt_of_ne ne with a|a
  · obtain ⟨e,es,m,f,b⟩ := k
    have r := w _ f
    have z := line_plan (tail_plan s y) true es
    rw [clean (σ:=true) (x:=y) (l:=es) (fun i h => u.2 i (m.symm ▸ List.mem_cons_of_mem e h))] at z
    rw [suffix,m,line]
    exact prev (beginAt (σ:=true) a co r (fun _ => b) z) F.neg
      (fun i h => r.down (u.1 i h))
  obtain ⟨e,es,m,f⟩ := l
  have z := line_plan (line_plan (tail_plan s y) true F.pos) false es
  rw [clean u.2,clean (σ:=false) (x:=y) (l:=es)
    (fun i h => u.1 i (m.symm ▸ List.mem_cons_of_mem e h))] at z
  rw [suffix,m,line]
  exact beginAt (σ:=false) a co (w _ f) (fun h => (Bool.false_ne_true h).elim) z

theorem inside (co : Nat.Coprime s.a s.b) (ne : s.x≠s.y)
    (l : begins F) (k : extra F) (u : F.sat y) (t : on y) :
    ∃ x, off x ∧ Carry (body s F) (capacity s v) (table s x) (stop s v) (change s) := by
  let z : Bits v := fun i => if i.val=0 then false else y i
  have o : off z := by intro i h;simp [z,h]
  have a : (openSlab s v).Plan (capacity s v) (table s z) (table s z) 0 :=
    Plain.plan (Seam.upper s z) (grid_ok _ _ _) (.refl _) false
  have p : ∀ i,z i=true → init z i=true := by intro i e;simp [init,e]
  have w := route co ne l k u o t (fun i h => by simp [z,h]) (init z) p 0
  have f := (free a).seq w
  rw [zero_add] at f
  exact ⟨z,o,f⟩

end Swap

end

end Twin.Rays
