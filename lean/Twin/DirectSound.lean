import Twin.DirectLayout

namespace Twin.Direct
open Finset

namespace Layout
open Clock
variable {n : ℕ} (G : Graph n) (k : ℕ)

def owner : Id G k → Fin n
  | .inl (i,_) => i
  | .inr (e,_) => x G e

def group (p : Id G k → Bool) (i) :=
  (univ.filter (fun j => p j=true)).filter (fun j => owner G k j=i)

def marked (p : Id G k → Bool) :=
  univ.filter (fun i => ∀ j, p (.inl (i,j))=true)

variable {G k} {p : Id G k → Bool} {d : Id G k → Slot k}

theorem free (g : check (trace G k).line p d) : G.Free (marked G k p) := by
  intro i j h a qi qj
  let e : Arc G := ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h,a⟩⟩
  have b : (panel G k i).full p := (mem_filter.mp qi).2
  have c : (panel G k j).full p := (mem_filter.mp qj).2
  have r (z) : d (.inr (e,z)) = d ((panel G k i).atId (absent k false)) :=
    (panel G k i).force g b (b:=false) (u:=false) rfl
  have s (z) : d (.inr (e,z)) = d ((panel G k j).atId (absent k z)) :=
    (panel G k j).force g c (b:=true) (u:=z) rfl
  exact (panel G k j).diff g c ((s false).symm.trans
    ((r false).trans ((r true).symm.trans (s true))))

theorem piece (g : check (trace G k).line p d) (i) :
    (group G k p i).card ≤ k+1 + if i∈marked G k p then 1 else 0 := by
  simp only [marked,mem_filter,mem_univ,true_and]
  apply (panel G k i).charge g
  intro z m
  obtain ⟨r,w⟩ := mem_filter.mp m
  refine ⟨(mem_filter.mp r).2,?_⟩
  subst i
  rcases z with ⟨u,j⟩|⟨e,b⟩
  · exact .inl ⟨j,rfl⟩
  exact .inr ⟨rfl,less (v:=hole k b) (edge G e).1 (by unfold gap;omega)⟩

theorem bound (g : check (trace G k).line p d) :
    yieldOf p ≤ n*(k+1)+(marked G k p).card := by
  have r := sum_le_sum (s:=univ) (fun i (_ : i∈univ) => piece g i)
  unfold group at r
  rw [sum_card_fiberwise_eq_card_filter] at r
  simpa [yieldOf,sum_add_distrib] using r

end Layout

end Twin.Direct
