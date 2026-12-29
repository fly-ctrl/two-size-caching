import Twin.TallyDigit

namespace Twin.Tally
open Finset Capsule Line Amount
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v h r q W z t : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {a b : Sheet}
variable {k : Seam.Kit s} {c : ℕ}

abbrev Item (v c : ℕ) := {G : CNF.Source (v+1) // G.length=c+2}

def accepts (g : Item v c) := ∃ a,CNF.sat g.val a
def mono (v : ℕ) (b : Bool) : CNF.Row3 (v+1) := fun _ => (0,b)
def bad (v c) : Item v c :=
  ⟨mono v true :: mono v false :: List.replicate c (mono v true),by simp⟩

theorem bad_no (v c) : ¬accepts (bad v c) := by
  rintro ⟨x,h⟩
  obtain ⟨_,a⟩ := h (mono v true) (by simp [bad])
  obtain ⟨_,b⟩ := h (mono v false) (by simp [bad])
  change x 0=true at a
  change x 0=false at b
  exact Bool.false_ne_true (b.symm.trans a)

open Classical

def yes : List (Item v c) → ℕ
  | [] => 0
  | g :: l => if accepts g then yes l + 1 else yes l

def no : List (Item v c) → ℕ
  | [] => 0
  | g :: l => if accepts g then no l else no l + 1

def extra (s : Spec) (G : List (Item v c)) := List.replicate (s.ca*s.cb) (bad v c) ++ G

theorem population (G : List (Item v c)) : yes G+no G=G.length := by
  induction G with
  | nil => rfl
  | cons g l ih =>
    rw [yes,no,List.length_cons]
    split <;> omega

theorem counts (s) (G : List (Item v c)) : yes (extra s G)=yes G ∧
    no (extra s G)=no G+s.ca*s.cb ∧ (extra s G).length=G.length+s.ca*s.cb := by
  unfold extra
  generalize s.ca*s.cb=n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,yes,no,if_neg (bad_no v c),
        if_neg (bad_no v c),List.length_cons]
    exact ⟨ih.1,by omega,by omega⟩

end
end Twin.Tally

