import Twin.MistComplete

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {s : Spec} {v : ℕ} {V U : Panel v} {F : Formula v}

def begins (F : Formula v) := ∃ e es,F.neg=e::es ∧ (e 0).val=0
def off (x : Bits v) := ∀ i : Fin v,i.val=0 → x i=false

def raised (v : ℕ) : Panel v := fun i => if i.val=1 then 2 else first v i
def openSlab (s : Spec) (v : ℕ) := Plain.slab s false false (raised v)

def suffix (s : Spec) (F : Formula v) := line s false F.neg (line s true F.pos (tail s v))
def body (s : Spec) (F : Formula v) := (openSlab s v).seq (suffix s F)

theorem term (s : Spec) (F : Formula v) :
    (body s F).duration*capacity s v=target s F*s.scale := area s F

theorem count (s : Spec) (F : Formula v) (a : begins F) (t) :
    ((body s F).out t).N.count=jobs s F+s.h := by
  obtain ⟨e,_,_,z⟩ := a
  let j : Fin (Cols v) := ⟨1,by unfold Cols;omega⟩
  have r : first v j=1 := by
    have hj : j=side (e 0) true := by
      apply Fin.ext
      simp only [side,j,↓reduceIte]
      omega
    rw [hj,first,weight_side]
    rfl
  have b : (∑ i,raised v i)=(∑ i,first v i)+1 := by
    calc
      _ = ∑ i, (first v i + if i=j then 1 else 0) := by
        apply sum_congr rfl
        intro i _
        have g : i.val=1 ↔ i=j := by rw [Fin.ext_iff]
        by_cases k : i=j
        · subst i
          rw [raised,if_pos (show j.val=1 by rfl),r,if_pos rfl]
        simp only [raised,g,k,↓reduceIte,add_zero]
      _ = _ := by rw [sum_add_distrib];simp
  have x : ((openSlab s v).out t).N.count=((head s v).out t).N.count+s.h := by
    rw [(show (openSlab s v).Shape _ _ from shape_plain s false false (raised v)).1,
        (show (head s v).Shape _ _ from shape_plain s false false (first v)).1,b]
    simp [pieces,add_mul]
  have y : ((openSlab s v).out t).N.count+((suffix s F).out (t+(head s v).duration)).N.count=
      jobs s F+s.h := by
    have z := (shape s F).1 t
    change (((head s v).out t).N.plus ((suffix s F).out (t+(head s v).duration)).N).count=_ at z
    rw [Net.count_plus] at z
    omega
  exact (Net.count_plus _ _).trans y

end
end Twin.Seam
