import Twin.RaysFourthPlan

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

variable {v : ℕ} {V W U : Panel v} {σ : Bool} {p : Triple v} {A : Block s (Cols v)}

variable {x y : Bits v} {F : Formula v}

theorem clausePlan (co : Nat.Coprime s.a s.b) (q : s.y<s.x) (r : Swap.Flip x y (p 0))
    (a : Capsule.advance true U (grid s x 1)) (m : D+s.ca=change s+s.cb) (l : y (p 1)=false) :
    Carry (clause s false p) (capacity s v) U (grid s y 1) D := by
  have j := test_plan (.refl (grid s y 1)) false p 1
  have k := test_plan (.refl (grid s y 1)) false p 2
  have b : debit false y p 1 1=0 := by simp [debit,l]
  have c : debit false y p 1 2=0 := by simp [debit]
  rw [b] at j
  rw [c] at k
  exact (firstRun co q r a m).seq (free (j.seq k))

def entry (F : Formula v) (y : Bits v) :=
  ∃ p es,F.neg=p::es ∧ (p 0).val=0 ∧ y (p 1)=false

theorem inside (co : Nat.Coprime s.a s.b) (q : s.y<s.x) (m : D+s.ca=change s+s.cb)
    (h : F.sat y) (b : Swap.on y) (u : entry F y) :
    ∃ x,off x ∧ Carry (body s F) (capacity s v) (table s x) (stop s v) D := by
  obtain ⟨p,l,e,g,z⟩ := u
  let x : Bits v := fun i => if i.val=0 then false else y i
  have o : off x := by intro i h;simp [x,h]
  have c : Swap.Flip x y (p 0) := ⟨g,o _ g,b _ g,by
    intro i t;have a : i.val≠0 := by omega
    simp [x,a]⟩
  have a : (openSlab s v).Plan (capacity s v) (table s x) (table s x) 0 :=
    Plain.plan (Seam.upper s x) (grid_ok _ _ _) (.refl _) false
  have j : ∀ i,x i=true → init x i=true := by intro i e;simp [init,e]
  have k := clausePlan co q c (Capsule.shift s j (p:=0) (.inl rfl)) m z
  have l' := line_plan (line_plan (tail_plan s y) true F.pos) false l
  rw [clean h.2,clean (σ:=false) (x:=y) (l:=l)
    (fun i t => h.1 i (e.symm ▸ List.mem_cons_of_mem p t))] at l'
  have v := (free a).seq (k.seq (free (l' y (fun _ => id) 1)))
  rw [zero_add,add_zero] at v
  rw [body,suffix,e,line]
  exact ⟨x,o,v⟩

end Border

end

end Twin.Rays
