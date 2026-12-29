import Twin.AmountBatch

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}
variable {N M : Net} {p q : N.Pick} {r u' : M.Pick}
variable {R : Finset ℕ}

def family (s : Spec) (R : Finset ℕ) (N : Net) (p : N.Pick) (T : ℕ) :=
  ∀ d∈insert (Gap.least s) R,∃ q,alternate s N T p q d

namespace family

theorem move (a : family s R N p T) (k : ℕ) : family s R (shift N k) p (T+k) := by
  intro r m
  obtain ⟨q,h⟩ := a _ m
  exact ⟨q,moved h _⟩

theorem insertOne (a : family s R N p T) (b : alternate s M T r u' d) :
    family s (insert d R) (N.plus M) (both p r) T := by
  intro t m
  by_cases g : t=d
  · subst t
    obtain ⟨q,e⟩ := a _ (mem_insert_self ..)
    exact ⟨_,twinRight b e.ok p⟩
  obtain ⟨q,e⟩ := a t (by simp only [mem_insert] at m ⊢;tauto)
  exact ⟨_,twin e b.ok r⟩

theorem build (h : R ⊆ list s) :
    ∃ (N : Net) (p : N.Pick) (T : ℕ),family s R N p T := by
  induction R using Finset.induction_on with
  | empty =>
    obtain ⟨A,T,a⟩ := Gap.realize (Gap.minimum s).2 (Gap.minimum s).1
    refine ⟨A.work,A.red,T,?_⟩
    intro d b
    simp only [mem_insert,notMem_empty,or_false] at b
    subst d
    exact ⟨A.blue,a⟩
  | @insert d R _ ih =>
    obtain ⟨N,p,T,a⟩ := ih (subset_trans (subset_insert ..) h)
    obtain ⟨b,_,c⟩ := listed.mp (h (mem_insert_self ..))
    obtain ⟨A,k,f⟩ := Gap.realize c b
    have e : alternate s (shift A.work T) (T+k) A.red A.blue d := by
      rw [add_comm T k]
      exact moved (N:=A.work) (p:=A.red) (q:=A.blue) f T
    exact ⟨_,_,_,(a.move k).insertOne e⟩

end family

def universal (k : Kit s) :=
  ∀ d∈list s,∃ q,alternate s k.A.work k.T k.A.red q d

theorem constant (s : Spec) : ∃ k : Kit s,universal k := by
  obtain ⟨N,p,T,f⟩ := family.build (Finset.Subset.refl (list s))
  obtain ⟨q,b⟩ := f _ (mem_insert_self ..)
  obtain ⟨i,j,u⟩ := tiers s
  exact ⟨⟨(⟨N,p,q⟩,T,i,j),b,u⟩,fun d e => f d (mem_insert_of_mem e)⟩

end
end Twin.Amount
