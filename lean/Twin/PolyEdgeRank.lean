import Twin.PolyScript

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

variable {I : Type} (f : I → ℕ) (h : Function.Injective f) (S : Finset I)
theorem ord_rank (i : Fin (orderBy f h S).length) :
    (S.filter (fun x => f x < f ((orderBy f h S).get i))).card=i.val := by
  let L := orderBy f h S
  have sorted : ∀ i j : Fin L.length, i < j → f (L.get i) ≤ f (L.get j) :=
    List.pairwise_iff_get.mp pair_orderBy
  have nd : L.Nodup := nodup_orderBy
  symm
  calc
    _ = (univ : Finset (Fin i.val)).card := (card_fin _).symm
    _ = _ := by
      apply card_bij (fun j _ => L.get ⟨j.val,j.isLt.trans i.isLt⟩)
      · intro j _
        let k : Fin L.length := ⟨j.val,j.isLt.trans i.isLt⟩
        have lt : k < i := j.isLt
        exact mem_filter.mpr ⟨mem_orderBy.mp (L.get_mem k),
          lt_of_le_of_ne (sorted k i lt) (fun e => lt.ne (nd.get_inj_iff.mp (h e)))⟩
      · intro a _ b _ e
        exact Fin.ext (congrArg (@Fin.val L.length) (nd.get_inj_iff.mp e))
      intro x hx
      obtain ⟨m,w⟩ := mem_filter.mp hx
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (mem_orderBy.mpr m : x ∈ L)
      have g : j<i := by_contra fun z => w.not_ge (sorted i j (lt_of_le_of_ne
        (le_of_not_gt z) (by rintro rfl; exact w.ne rfl)))
      exact ⟨⟨j.val,g⟩,mem_univ _,rfl⟩

variable {n : ℕ} (G : Graph n)
def earlier (u v : Fin n) :=
  (G.edges.filter (fun e => Rank.pair e < Rank.pair (u,v))).card
def AtEdge (t : ℕ) (w : Fin n) := ∃ u v : Fin n, u<v ∧ G u v=true ∧
  earlier G u v+1=t ∧ (w=u ∨ w=v)

theorem agenda_at (i : Fin G.agenda.length) (w : Fin n) :
    w ∈ G.agenda.get i ↔ AtEdge G i.val w := by
  let L := orderBy Rank.pair Rank.pair_inj G.edges
  let g := fun e : Fin n × Fin n => ({e.1,e.2} : Finset (Fin n))
  have get (j : Fin L.length) (b : j.val+1<G.agenda.length) :
      G.agenda.get ⟨j.val+1,b⟩ = g (L.get j) := by simp [Graph.agenda,g,L]
  have k (j : Fin L.length) : earlier G (L.get j).1 (L.get j).2=j.val :=
    ord_rank _ _ _ j
  constructor
  · rintro a
    obtain ⟨_|i,hi⟩ := i
    · simp [Graph.agenda] at a
    have b : i<L.length := by simpa [L,Graph.agenda] using hi
    let j : Fin L.length := ⟨i,b⟩
    have e : L.get j ∈ G.edges := mem_orderBy.mp (L.get_mem j)
    obtain ⟨u,v⟩ := (mem_filter.mp e).2
    refine ⟨_,_,u,v,congrArg Nat.succ (k j),?_⟩
    rw [get j hi] at a
    simpa [g] using a
  rintro ⟨u,v,lt,y,l,hv⟩
  have a : (u,v) ∈ G.edges := mem_filter.mpr ⟨mem_univ _,lt,y⟩
  obtain ⟨j,z⟩ := List.mem_iff_get.mp (mem_orderBy.mpr a : (u,v) ∈ L)
  have e := k j
  rw [z] at e
  have p : j.val+1=i.val := (congrArg Nat.succ e).symm.trans l
  have b : j.val+1<G.agenda.length := p.trans_lt i.isLt
  rw [← show (⟨j.val+1,b⟩ : Fin G.agenda.length)=i from Fin.ext p,get j b,z]
  simpa [g] using hv

end
end Twin.Poly
