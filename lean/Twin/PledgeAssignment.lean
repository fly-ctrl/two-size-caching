import Twin.PledgePath

namespace Twin.Pledge
open Finset Capsule Row
section

open Poly Relay
variable {F : File} {s : Spec} {q : Fin F.n → Bool} {d : Fin F.n → ℕ}

theorem choice_eq (q : Fin F.n → Bool) (d) : selected (typed F q d)=q := by
  funext i
  cases a : q i <;> simp [selected,typed,i.isLt,a]

theorem restored (h : F.line.Fixed q F.C d) :
    F.line.Fixed (selected (typed F q d)) F.C (base (typed F q d)) := by
  have y (i : Fin F.n) (e : q i=true) : base (typed F q d) i=d i := by
    simp [base,typed,i.isLt,e]
  rw [choice_eq]
  constructor
  · intro i a
    rw [y i a]
    exact h.1 i a
  intro i j g a b l r
  rw [y i a,y j b]
  exact h.2 i j g a b l r

def paid (F : File) (s : Spec) (w : ℕ → ℕ) :=
  ∑ i : Fin F.n,if 0<w i.val then s.fee (F.size i.val) else 0

theorem earned (w : ℕ → ℕ) : paid F s w=F.line.value s (selected w) := by
  unfold paid Line.value
  simp only [size_get,selected,decide_eq_true_eq]

def fit (F : File) (w : ℕ → ℕ) :=
  (∀ i : Fin F.n,0<w i.val →
    F.size i.val ∣ w i.val-1 ∧ w i.val-1+F.size i.val≤F.C) ∧
  ∀ i j : Fin F.n,i.val≠j.val → 0<w i.val → 0<w j.val →
    F.endpt false i.val<F.endpt true j.val → F.endpt false j.val<F.endpt true i.val →
    Apart (w i.val-1) (F.size i.val) (w j.val-1) (F.size j.val)

theorem fit_iff (w : ℕ → ℕ) :
    fit F w ↔ F.line.Fixed (selected w) F.C (base w) := by
  simp only [Line.Fixed,fit,selected,decide_eq_true_eq,size_get,Ne,← Fin.ext_iff]
  rfl

def testPath (F : File) (s : Spec) (w : ℕ → ℕ) :=
  F.full s ∧ F.m=F.n*2 ∧ F.line.Word s ∧ fit F w ∧ F.Z≤paid F s w

theorem layout_iff : fixedPath s F ↔
    ∃ w,(∀ i,w i≤F.C+1) ∧ testPath F s w := by
  simp only [testPath,fit_iff,earned]
  constructor
  · rintro ⟨v,e,a,q,d,h,z⟩
    exact ⟨_,present_bound h,v,e,a,restored h,by rw [choice_eq];exact z⟩
  rintro ⟨_,_,v,e,a,h,z⟩
  exact ⟨v,e,a,_,_,h,z⟩

end
end Twin.Pledge

