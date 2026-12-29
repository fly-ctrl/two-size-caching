import Twin.WrapperSound
namespace Twin.Wrap
open Row Series Sequence Reduction

variable {s : Spec} {n k r : ℕ} {F : ℕ → Graph n}

theorem to_body (hk : 0 < k) (a : Has s F k r) : Has s (stages F k) k (r+2) := by
  obtain ⟨P,b⟩ := a
  let Z := entry n k
  let W : ℕ → Finset (Col n k)
    | 0 => Z
    | 1 => Z
    | i+2 => (P i).map (shift n k).toEmbedding
  refine ⟨W,⟨?_,?_⟩⟩
  · rintro (_|_|t) _ h
    · exact ⟨entry_card _ hk,initial _ _⟩
    · exact ⟨entry_card _ hk,enter_joint _ hk⟩
    · obtain ⟨e,f⟩ := b.localSet t (Nat.zero_le _) (by omega)
      exact ⟨(Finset.card_map _).trans e,(real_free _ hk _).mpr f⟩
  · rintro (_|_|t) _ h
    · exact below.refl _
    · exact real_below s hk _ (b.localSet 0 le_rfl (by omega)).1
    · exact (below_map _ _ _ _).mpr (b.move t (Nat.zero_le _) (by omega))

theorem iff_body (s : Spec) (F : ℕ → Graph n) (r : ℕ) (hk : 2 ≤ k) :
    Has s F k r ↔ Has s (stages F k) k (r+2) :=
  ⟨to_body (by omega),from_body hk⟩

theorem compatible_tests {G : Graph n} {S : Finset (Fin n)}
    (h : G.Free S) (s : Spec) (k : ℕ) : Compatible S (tests s G k) :=
  h.ok.copies _

theorem cat {A B : Tests n} {S : Finset (Fin n)} :
    Compatible S (A ++ B) ↔ Compatible S A ∧ Compatible S B := by
  constructor
  · intro h
    exact ⟨fun M g => h M (List.mem_append.mpr (.inl g)),
      fun M g => h M (List.mem_append.mpr (.inr g))⟩
  rintro ⟨a,b⟩ M g
  exact (List.mem_append.mp g).elim (a M) (b M)

theorem spare_body (F : ℕ → Graph n) (s : Spec) (k r l : ℕ) :
    Compatible (spare n k) (blocks s (stages F k) k (l+2) r) := by
  induction r generalizing l with
  | zero => simp [blocks,Compatible]
  | succ r ih =>
    rw [blocks,cat]
    exact ⟨compatible_tests (use_spare (F l) k) _ _, ih (l+1)⟩

theorem joint (s : Spec) {k : ℕ} (hk : 0 < k) (hn : 0 < n) :
    ∃ M ∈ tests s (jointGraph n k) k, Gate.Switch M (team n k) (lower n k) (upper n k) := by
  let j : Col n k := ⟨k+1,by unfold slots; omega⟩
  refine ⟨{upper n k,j},?_,?_⟩
  · exact included _ _ _ (((jointGraph n k).agenda_mem _).mpr (.inr
      ⟨upper n k,j,by simp [upper,j],by simp [jointGraph,upper,j],rfl⟩))
  · constructor
    · simp [lower,upper,j,Fin.ext_iff,hk.ne]
    · simp
    · simp [team,lower]
    intro i hi
    simp only [team,Finset.mem_filter] at hi
    simp [upper,j,Fin.ext_iff]
    omega

theorem near (s : Spec) (F : ℕ → Graph n) (r : ℕ) (hn : 0 < n) (hk : 0 < k) :
    Near s k (entry n k) (blocks s (stages F k) k 0 (r+2)) s.gap := by
  obtain ⟨M,m,sw⟩ := joint s hk hn
  obtain ⟨L,R,eq⟩ := List.append_of_mem m
  have c := compatible_tests (enter_joint n hk) s k
  have d := compatible_tests (exit_joint n hk) s k
  rw [eq,cat] at c d
  have right : Compatible (spare n k) R := fun u h => d.2 _ (List.mem_cons_of_mem _ h)
  have after := Offer.near (same (spare_card n hk)
    (cat.mpr ⟨right,spare_body F s k r 0⟩) (s:=s))
  have step : Transfer s k M (entry n k) (spare n k) s.gap := by
    have b : Transfer s (entry n k).card M (entry n k) (spare n k) s.gap := sw.transfer s
    rw [entry_card n hk] at b
    exact b
  have w := link (entry_card n hk) step after
  rw [Nat.add_zero] at w
  have before := compatible_tests (initial n k) s k
  have v := extend (entry_card n hk) before (extend (entry_card n hk) c.1 w)
  rw [blocks,blocks]
  change Near s k (entry n k) (tests s (initGraph n k) k ++
    (tests s (jointGraph n k) k ++ blocks s (stages F k) k 2 r)) s.gap
  rw [eq,List.append_assoc,List.cons_append]
  exact v

end Twin.Wrap
