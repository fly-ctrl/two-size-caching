import Twin.Stable

namespace Twin.Calendar.Visits
open Row Series
variable {n k l r : ℕ} {F : ℕ → Graph n} {s : Spec} {X Y : Row n}

theorem legal (q : Visits s (k*s.L) (blocks s F k l r) X Y) (pos : 0 < r) :
    ∃ S, Legal s F k l r S ∧ sums (Row.mark s (S l)) ≤ X := by
  induction r generalizing l X with
  | zero => omega
  | succ r ih =>
    rw [blocks] at q
    obtain ⟨P,u,b⟩ := q.split
    obtain ⟨R,c,ok,left,right⟩ := u.solve
    by_cases z : r = 0
    · refine ⟨fun _ => R,⟨?_,?_⟩,left⟩
      · intro i h e
        have : i = l := by omega
        subst i
        exact ⟨c,ok⟩
      · intro i h e
        omega
    obtain ⟨T,d,ff⟩ := ih b (by omega)
    let A := fun i => if i = l then R else T i
    refine ⟨A,⟨?_,?_⟩,by simpa only [A,if_true] using left⟩
    · intro i h e
      by_cases y : i = l
      · subst i
        simpa only [A,if_true] using And.intro c ok
      · simpa only [A,if_neg y] using d.localSet i (by omega) (by omega)
    · intro i h e
      have ne : i+1 ≠ l := by omega
      by_cases y : i = l
      · subst i
        simpa only [A,if_true,if_neg ne] using to_prefix (ff.trans right)
      · simpa only [A,if_neg y,if_neg ne] using d.move i (by omega) (by omega)

end Twin.Calendar.Visits
