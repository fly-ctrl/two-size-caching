import Twin.Inspect

namespace Twin.Calendar
open Net Sequence Series

variable {n k l r : ℕ} {s : Spec} {S U : Finset (Fin n)}
    {M : Finset (Fin n)} {A B : Tests n} {F : ℕ → Graph n}

def Ready (s : Spec) (k : ℕ) (S : Finset (Fin n)) (A : Tests n) :=
  ∀ t, ∃ G : Finset (Fin n), G.card = k ∧ Route (build s t A) (k*s.L) t (dates s t A)
    (Row.pre (Row.mark s S)) (Row.pre (Row.mark s G))

theorem Ready.cons (card : S.card=k) (ok : (S ∩ M).card ≤ 1)
    (shift : Row.below (Row.mark s S) (Row.mark s U)) (a : Ready s k U A) :
    Ready s k S (M::A) := by
  intro t
  obtain ⟨G,b,q⟩ := a (nextDate s t M)
  have x := cycle_route s t M S ok
  rw [card] at x
  exact ⟨G,b,Route.join (cycle_block _ _ _) (schedule _ _ _) x q shift⟩

theorem Ready.same (card : S.card=k) (ok : Compatible S A) : Ready s k S A := by
  induction A with
  | nil =>
    intro t
    have x := rest_route s t S
    rw [card] at x
    exact ⟨S,card,x⟩
  | cons M A ih =>
    exact Ready.cons card (ok M List.mem_cons_self) (Row.below.refl _)
      (ih (fun i h => ok i (List.mem_cons_of_mem _ h)))

theorem Ready.prefix (card : S.card=k) (ok : Compatible S A) (ne : A ≠ [])
    (shift : Row.below (Row.mark s S) (Row.mark s U)) (a : Ready s k U B) :
    Ready s k S (A++B) := by
  induction A with
  | nil => contradiction
  | cons M A ih =>
    have pass := ok M List.mem_cons_self
    by_cases e : A = []
    · subst A
      exact a.cons card pass shift
    exact Ready.cons card pass (Row.below.refl _)
      (ih (fun i h => ok i (List.mem_cons_of_mem _ h)) e)

theorem from_legal {X : ℕ → Finset (Fin n)} (a : Legal s F k l r X) (p : 0 < r) :
    Ready s k (X l) (blocks s F k l r) := by
  induction r generalizing l with
  | zero => omega
  | succ r ih =>
    rw [blocks]
    obtain ⟨c,g⟩ := a.localSet l le_rfl (by omega)
    have ok : Compatible (X l) (Reduction.tests s (F l) k) := g.ok.copies _
    by_cases z : r = 0
    · subst r
      rw [blocks,List.append_nil]
      exact Ready.same c ok
    have h : Legal s F k (l+1) r X :=
      ⟨fun i y d => a.localSet i (by omega) (by omega),
       fun i y d => a.move i (by omega) (by omega)⟩
    exact Ready.prefix c ok (nonempty _ _ _) (a.move l le_rfl (by omega)) (ih h (by omega))

end Twin.Calendar
