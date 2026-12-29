import Twin.DirectRank

namespace Twin.Direct
open Finset

/-! In a row of k+2 local identities the two holes expose all
but the last identity and all but the first one, respectively. -/
namespace Clock
abbrev Slot (k : ℕ) := Fin (k+2)
def gap (k : ℕ) := 2*k+6
def mark (k v r : ℕ) := v*gap k + r
def head (k : ℕ) : Slot k := ⟨0,by omega⟩
def tail (k : ℕ) : Slot k := ⟨k+1,by omega⟩
def hole (k : ℕ) (b : Bool) := if b then k+4 else k+1
def absent (k : ℕ) (b : Bool) := if b then head k else tail k
variable {k : ℕ}
def openAt (s : Slot k) := if s.val=k+1 then k+2 else s.val
def closeAt (s : Slot k) := if s.val=0 then k+3 else k+4+s.val

theorem length (s : Slot k) : openAt s < closeAt s := by
  unfold openAt closeAt
  split_ifs <;> omega

theorem live (u : Slot k) (v : Slot k) : openAt u < closeAt v := by
  unfold openAt closeAt
  split_ifs <;> omega

theorem opens {u v : Slot k} (h : u<v) : openAt u < openAt v := by
  change u.val<v.val at h
  unfold openAt
  split_ifs <;> omega

theorem closes {u v : Slot k} (h : u<v) : closeAt u < closeAt v := by
  change u.val<v.val at h
  unfold closeAt
  split_ifs <;> omega

theorem inRange (s : Slot k) : closeAt s < gap k := by
  unfold closeAt gap
  split <;> omega

theorem gap_lt (k : ℕ) (b) : hole k b < gap k := by
  cases b <;> simp [hole,gap] <;> omega

theorem left (s : Slot k) : hole k false < closeAt s := by
  simp only [hole, Bool.false_eq_true, ↓reduceIte, closeAt]
  split <;> omega

theorem through (s : Slot k) (b) (n : s ≠ absent k b) :
    openAt s < hole k b ∧ hole k b < closeAt s := by
  have e : s.val≠(absent k b).val := fun h => n (Fin.ext h)
  cases b <;> simp only [absent,head,tail,hole,openAt,closeAt,Bool.false_eq_true,
    ↓reduceIte] at e ⊢ <;> split_ifs <;> omega

theorem miss (s : Slot k) (b) (l : openAt s ≤ hole k b) (r : hole k b ≤ closeAt s) :
    s ≠ absent k b := by
  rintro rfl
  cases b <;> simp [absent,head,tail,hole,openAt,closeAt] at l r

theorem less {i j u v : ℕ} (e : i<j) (l : u<gap k) : mark k i u < mark k j v :=
  Rank.radix e l

theorem stuck {i j u v t : ℕ} (l : mark k i u ≤ mark k j v)
    (r : mark k j v ≤ mark k i t) (b : t<gap k) (g : v<gap k) :
    i=j ∧ u≤v ∧ v≤t := by
  have q : i=j := le_antisymm (le_of_not_gt fun h => not_lt_of_ge l (less h g))
    (le_of_not_gt fun h => not_lt_of_ge r (less h b))
  subst j
  unfold mark at l r
  exact ⟨rfl,Nat.le_of_add_le_add_left l,Nat.le_of_add_le_add_left r⟩
end Clock

end Twin.Direct
