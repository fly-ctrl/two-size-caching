import Twin.Tail

/-! The charge from one reset consumes the decreases in two disjoint
preceding periods. Only the one exceptional item can raise a prefix. -/
namespace Twin.Calendar
open Finset

structure Log where
  z : ℕ → ℕ
  p : ℕ → ℕ
  e : ℕ → ℕ

namespace Log
variable (H : Log) {Y b w u v t : ℕ}

def ordinary (Y t : ℕ) :=
  H.z t + H.p t ≤ H.z (t-1) ∧
  H.z t + H.e t ≤ H.z (t-1) + H.p (t-Y)

def stretch (Y u v : ℕ) := ∀ t, u < t → t ≤ v → H.ordinary Y t

def restart (Y a t v : ℕ) :=
  H.z t ≤ H.z (t-1) + H.e (t-Y) + if t=v then a else 0

variable {H}

theorem stretch.weaken (h : H.stretch Y u v) {x y} (l : u ≤ x) (r : y ≤ v) :
    H.stretch Y x y := fun t g f => h t (l.trans_lt g) (f.trans r)

theorem stretch.fall (h : H.stretch Y u v) (a : u ≤ v) : H.z v ≤ H.z u := by
  induction v,a using Nat.le_induction with
  | base => exact le_rfl
  | succ n l ih =>
    have e := (h (n+1) (by omega) le_rfl).1
    rw [Nat.add_sub_cancel] at e
    exact (Nat.le_of_add_right_le e).trans (ih (h.weaken le_rfl (by omega)))

theorem stretch.clean (h : H.stretch Y u v) (s : H.z u < H.z v + b)
    (mul : ∀ i, u < i → i ≤ v → b ∣ H.p i ∧ b ∣ H.e i)
    (a : u+Y < t) (c : t ≤ v) : H.e t = 0 := by
  have p := (h (t-Y) (by omega) (by omega)).1
  have l := (h.weaken (x:=u) (y:=t-Y-1) le_rfl (by omega)).fall (by omega)
  have g := (h.weaken (x:=t-Y) (y:=v) (by omega) le_rfl).fall (by omega)
  have z := Nat.eq_zero_of_dvd_of_lt (mul (t-Y) (by omega) (by omega)).1 (by omega)
  have e := (h t (by omega) c).2
  have f := (h.weaken (x:=u) (y:=t-1) le_rfl (by omega)).fall (by omega)
  have r := (h.weaken (x:=t) (y:=v) (by omega) le_rfl).fall c
  exact Nat.eq_zero_of_dvd_of_lt (mul t (by omega) c).2 (by omega)

theorem saved (h : H.stretch Y u (u+Y+Y)) (l : w ≤ Y) :
    H.z (u+Y+w) + H.z (u+w) + ∑ i ∈ range w, H.e (u+Y+i+1) ≤ H.z (u+Y)+H.z u := by
  induction w with
  | zero => simp
  | succ n ih =>
    have a := (h (u+Y+n+1) (by omega) (by omega)).2
    have d := (h (u+n+1) (by omega) (by omega)).1
    rw [Nat.add_sub_cancel,show u+Y+n+1-Y=u+n+1 by omega] at a
    rw [Nat.add_sub_cancel] at d
    rw [sum_range_succ,Nat.add_succ,Nat.add_succ u n,Nat.succ_eq_add_one,Nat.succ_eq_add_one (u+n)]
    specialize ih (by omega)
    omega

theorem spent {a : ℕ} (h : ∀ i, i < Y →
    H.restart Y a (u+Y+Y+i+1) (u+Y+Y+1)) (l : w ≤ Y) :
    H.z (u+Y+Y+w) ≤ H.z (u+Y+Y) + (∑ i ∈ range w, H.e (u+Y+i+1)) +
      if w=0 then 0 else a := by
  induction w with
  | zero => simp
  | succ n ih =>
    specialize ih (by omega)
    have f := h n (by omega)
    rw [restart,Nat.add_sub_cancel,show u+Y+Y+n+1-Y=u+Y+n+1 by omega] at f
    rw [sum_range_succ,Nat.add_succ,Nat.succ_eq_add_one]
    by_cases z : n = 0
    · subst n; simp at ih f ⊢; omega
    simp only [if_neg z, if_neg (show n+1 ≠ 0 by omega)] at ih ⊢
    rw [if_neg (show u+Y+Y+n+1 ≠ u+Y+Y+1 by omega)] at f
    omega

theorem reset {a : ℕ} (h : H.stretch Y u (u+Y+Y))
    (q : ∀ t, u+Y+Y < t → t ≤ u+Y+Y+Y → H.restart Y a t (u+Y+Y+1)) :
    H.z (u+Y+Y+Y) ≤ H.z u + a := by
  have p := saved h le_rfl
  have b := spent (Y:=Y) (u:=u) (H:=H) (a:=a)
    (fun i j => q _ (by omega) (by omega)) le_rfl
  split_ifs at b <;> omega

end Log
end Twin.Calendar
