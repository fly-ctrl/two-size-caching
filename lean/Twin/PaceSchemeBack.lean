import Twin.PaceSchemeLift

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace Scheme
variable {A : Scheme}

theorem decode (hr : 0<A.steps) (a : A.graph.Clique A.steps) : A.yes := by
  obtain ⟨X,f,h⟩ := a
  have g (t : ℕ) (u : t≤A.steps) (i) :
      A.layer (X t i)=t ∧ A.lane (X t i)=i := f t u i
  have pair (t u w : ℕ) (b : t<A.steps) (e : t≤u) (v : u≤t+1) (y : t≤w)
      (p : w≤t+1) (i j) (m : (u,i)≠(w,j)) :=
    ((A.link _ _).mp (h t b u e v w y p i j m)).1
  have band (t : ℕ) (u : t≤A.steps) : ∃ s, s<A.steps ∧ s≤t ∧ t≤s+1 :=
    ⟨t-1,by omega,by omega,by omega⟩
  refine ⟨fun t i => A.symbol (X t i),?_,?_,?_⟩
  · intro t u i
    obtain ⟨s,b,e,v⟩ := band t u
    obtain ⟨w,y,p,ne⟩ : ∃ w, s≤w ∧ w≤s+1 ∧ t≠w := by
      by_cases q : t=s
      · exact ⟨s+1,by omega,by omega,by omega⟩
      exact ⟨s,le_rfl,by omega,q⟩
    have loc := (pair s t w b e v y p i i (by simp [ne])).1
    rw [node,(g t u i).1,(g t u i).2] at loc
    exact ⟨(A.idx.symm (X t i)).2.2.isLt,loc⟩
  · intro t u i j ne
    obtain ⟨s,b,e,v⟩ := band t u
    have z := (pair s t t b e v e v i j (by simp [ne])).2.1
    rw [(g t u i).1,(g t u j).1,(g t u i).2,(g t u j).2] at z
    exact z rfl
  intro t b i j
  have z := (pair t t (t+1) b le_rfl (by omega) (by omega) le_rfl i j (by simp)).2.2
  rw [(g t b.le i).1,(g (t+1) b j).1,(g t b.le i).2,(g (t+1) b j).2] at z
  exact z rfl

theorem equivalence (hr : 0<A.steps) : A.yes ↔ A.graph.Clique A.steps :=
  ⟨clique,decode hr⟩
end Scheme

end
end Twin.Pace

