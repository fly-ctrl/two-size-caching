import Twin.Shift

/-!
Repeated sweeps of a sequence of different conflict graphs. A legal sequence
has the same cardinality in each period and all column prefixes nonincreasing.
-/
namespace Twin.Series
open Row Sequence Reduction

variable {n : ℕ} (s : Spec) (F : ℕ → Graph n) (k : ℕ)

def blocks (l : ℕ) : ℕ → Tests n
  | 0 => []
  | r+1 => tests s (F l) k ++ blocks (l+1) r

structure Legal (l r : ℕ) (S : ℕ → Finset (Fin n)) : Prop where
  localSet : ∀ i, l ≤ i → i < l+r → (S i).card = k ∧ (F i).Free (S i)
  move : ∀ i, l ≤ i → i+1 < l+r → below (mark s (S i)) (mark s (S (i+1)))

def Has (r : ℕ) := ∃ S, Legal s F k 0 r S

theorem nonempty (G : Graph n) : tests s G k ≠ [] := by
  exact List.ne_nil_of_mem (blank_mem s G k)

variable {s F k} {l r : ℕ} {V W : Row n} {S : ℕ → Finset (Fin n)}

theorem forward (a : Legal s F k l r S) (pos : 0 < r) :
    Offer s k (S l) (blocks s F k l r) := by
  induction r generalizing l with
  | zero => omega
  | succ r ih =>
    rw [blocks]
    obtain ⟨card,h⟩ := a.localSet l le_rfl (by omega)
    have ok : Compatible (S l) (tests s (F l) k) := h.ok.copies _
    by_cases z : r = 0
    · subst r
      rw [blocks,List.append_nil]
      exact same card ok
    have rest : Legal s F k (l+1) r S :=
      ⟨fun i a1 a2 => a.localSet i (by omega) (by omega),
       fun i a1 a2 => a.move i (by omega) (by omega)⟩
    exact prepend card ok (nonempty _ _ _) (a.move l le_rfl (by omega)) (ih rest (by omega))

theorem backward (q : Runs s (k*s.L) (blocks s F k l r) V W) (pos : 0 < r) :
    ∃ S, Legal s F k l r S ∧ below V (mark s (S l)) := by
  induction r generalizing l V with
  | zero => omega
  | succ r ih =>
    rw [blocks] at q
    obtain ⟨P,u,b⟩ := q.split
    obtain ⟨Q,left,f,right⟩ := stable_between u
    obtain ⟨R,c,eq,ok⟩ := Graph.decode_set f
    subst Q
    by_cases z : r = 0
    · refine ⟨fun _ => R,⟨?_,?_⟩,left⟩
      · intro i h e
        have : i = l := by omega
        subst i
        exact ⟨c,ok⟩
      · intro i h e
        omega
    obtain ⟨T,d,ff⟩ := ih b (by omega)
    let X := fun i => if i = l then R else T i
    refine ⟨X,⟨?_,?_⟩,by simpa only [X,if_true] using left⟩
    · intro i h e
      by_cases y : i = l
      · subst i
        simpa only [X,if_true] using And.intro c ok
      · simpa only [X,if_neg y] using d.localSet i (by omega) (by omega)
    · intro i h e
      have ne : i+1 ≠ l := by omega
      by_cases y : i = l
      · subst i
        simpa only [X,if_true,if_neg ne] using right.trans ff
      · simpa only [X,if_neg y,if_neg ne] using d.move i (by omega) (by omega)

end Twin.Series
