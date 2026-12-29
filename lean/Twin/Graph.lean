import Twin.Rounds
import Twin.Time

/-! The input is the upper triangle of an arbitrary Boolean adjacency matrix. -/
namespace Twin
open Row Sequence
abbrev Graph (n : ℕ) := Fin n → Fin n → Bool
namespace Graph
variable {n : ℕ} (G : Graph n)

def Free (S : Finset (Fin n)) : Prop :=
  ∀ i j, i < j → G i j = true → i ∈ S → j ∈ S → False

def Independent (k : ℕ) := ∃ S : Finset (Fin n), S.card = k ∧ G.Free S

def edges := Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ G e.1 e.2 = true)

def agenda : Tests n :=
  ∅ :: (orderBy Rank.pair Rank.pair_inj G.edges).map (fun e => {e.1,e.2})

theorem agenda_mem (M : Finset (Fin n)) :
    M ∈ G.agenda ↔ M = ∅ ∨ ∃ i j, i < j ∧ G i j = true ∧ M = {i,j} := by
  simp only [agenda, List.mem_cons, List.mem_map, mem_orderBy, edges, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (h|⟨⟨i,j⟩,⟨h,g⟩,eq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i,j,h,g,eq.symm⟩
  · rintro (h|⟨i,j,h,g,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨i,j⟩,⟨h,g⟩,rfl⟩

theorem agenda_len : G.agenda.length = G.edges.card + 1 := by simp [agenda]

variable {G}
theorem Free.ok {S : Finset (Fin n)} (f : G.Free S) : Compatible S G.agenda := by
  intro M h
  rcases (G.agenda_mem M).mp h with rfl|⟨i,j,lt,g,rfl⟩
  · simp
  by_cases hi : i ∈ S
  · have hj := f i j lt g hi
    have sub : S ∩ {i,j} ⊆ ({i} : Finset (Fin n)) := by
      intro v hv
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv.2 with e|e
      · exact e
      · subst v; exact (hj hv.1).elim
    exact (Finset.card_le_card sub).trans (by simp)
  have sub : S ∩ {i,j} ⊆ ({j} : Finset (Fin n)) := by
    intro v hv
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv.2 with e|e
    · subst v; exact (hi hv.1).elim
    · exact e
  exact (Finset.card_le_card sub).trans (by simp)

theorem decode_set {s : Spec} {k : ℕ} {P : Row n}
    (h : Runs s (k*s.L) G.agenda P P) :
    ∃ S : Finset (Fin n), S.card = k ∧ P = mark s S ∧ G.Free S := by
  obtain ⟨_,q⟩ := h.fixed (M := ∅) (List.mem_cons_self)
  obtain ⟨S,card,eq⟩ := h.initial.decode q.filter
  refine ⟨S,card,eq,?_⟩
  intro i j lt g hi hj
  obtain ⟨_,b⟩ := h.fixed ((G.agenda_mem {i,j}).mpr (.inr ⟨i,j,lt,g,rfl⟩))
  exact b.exclude lt (by simp [eq,mark,hi]) (by simp [eq,mark,hj])

theorem decode {s : Spec} {k : ℕ} {P : Row n}
    (h : Runs s (k*s.L) G.agenda P P) : G.Independent k := by
  obtain ⟨S,c,_,f⟩ := decode_set h
  exact ⟨S,c,f⟩

end Graph

namespace Reduction
variable {n : ℕ} (s : Spec) (G : Graph n) (k : ℕ)

def tests : Tests n := copies G.agenda (rounds s n k)
def net : Net := build s 0 (tests s G k)
def cap (s : Spec) (k : ℕ) := k*s.L
def trials : ℕ := rounds s n k * (G.edges.card + 1)
def target :=
  k * (s.h*s.cb + trials s G k * (s.m*s.ca + 2*s.h*s.cb))

theorem included {M : Finset (Fin n)} (h : M ∈ G.agenda) : M ∈ tests s G k := by
  rw [tests, rounds, copies, List.mem_append]
  exact Or.inl h

theorem blank_mem : ∅ ∈ tests s G k := included s G k List.mem_cons_self

theorem tests_len : (tests s G k).length = trials s G k := by
  rw [tests, copies_len, Graph.agenda_len, trials]

theorem target_eq :
    s.scale * target s G k = terminal s 0 (tests s G k) * cap s k := by
  simp only [terminal, tests_len, target, cap, duration, Nat.zero_add, Spec.x, Spec.y,
    Spec.scale]
  have eq : s.a * s.m = s.L := s.a_mul_m
  have eq' : s.b * s.h = s.L := s.b_mul_h
  calc
    _ = k * (s.a*s.cb*(s.b*s.h) +
        trials s G k * (s.b*s.ca*(s.a*s.m) + 2*s.a*s.cb*(s.b*s.h))) := by ring
    _ = _ := by rw [eq, eq']; ring

theorem valid : (net s G k).Good s (n+1) 0 (terminal s 0 (tests s G k)) :=
  good _ _ _

theorem graph_net :
    G.Independent k ↔ ∃ p : (net s G k).Pick,
    (net s G k).Fits p (cap s k) ∧ target s G k ≤ (net s G k).gain s p := by
  have h (p : (net s G k).Pick) :
      (net s G k).Packed p (cap s k) 0 (terminal s 0 (tests s G k)) ↔
      (net s G k).Fits p (cap s k) ∧ target s G k ≤ (net s G k).gain s p := by
    rw [(valid s G k).packed_iff, ← target_eq, Nat.mul_le_mul_left_iff s.scale_pos]
  constructor
  · rintro ⟨S,card,f⟩
    refine ⟨choose s 0 S (tests s G k), (h _).mp ?_⟩
    have q := (realize s 0 S (f.ok.copies (rounds s n k))).1
    rw [card] at q
    exact q
  · rintro ⟨p,g⟩
    obtain ⟨_,_,e,_⟩ := extract ((h p).mpr g)
    obtain ⟨_,fixed⟩ := stable e
    exact Graph.decode fixed

theorem ceiling {p : (net s G k).Pick} (h : (net s G k).Fits p (cap s k)) :
    (net s G k).gain s p ≤ target s G k := by
  apply Nat.le_of_mul_le_mul_left _ s.scale_pos
  rw [target_eq]
  exact (valid s G k).bound p h

theorem jobs :
    (net s G k).count + ((tests s G k).map Finset.card).sum =
    n*s.h + trials s G k * (n*(s.m + 2*s.h) + 1) := by
  rw [net, Sequence.count, tests_len]

end Reduction
end Twin
