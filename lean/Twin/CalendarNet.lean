import Twin.Forward

namespace Twin.Calendar
open Net
variable {n : ℕ} (s : Spec) (A : Tests n)

def start := pause s
def finish := dates s (start s) A
def length := finish s A + pause s

def base := ((rest s n 0).plus (build s (start s) A)).plus (rest s n (finish s A))
def net := cover s n (length s A) (mode (base s A) s) (base s A)

theorem initial : Block s n (rest s n 0) 0 (start s) := by
  simpa [start] using rest_block (n:=n) s 0

theorem middle : Block s n (build s (start s) A) (start s) (finish s A) := schedule _ _ _

theorem base_block : Block s n (base s A) 0 (length s A) :=
  ((initial s).join (middle s A)).join (rest_block _ _)

theorem net_good : (net s A).Good s (width n) 0 (length s A) :=
  cover_good (base_block _ _).good

theorem time_div (u : ℕ) (e : s.y ∣ u) : s.y ∣ dates s u A := by
  induction A generalizing u with
  | nil => exact dvd_add e (by simp [pause])
  | cons m A ih =>
    rw [dates]
    apply ih
    have h : s.y ∣ W s := Nat.dvd_lcm_right _ _
    exact dvd_add (dvd_add (dvd_add e (by simp [pause])) (dvd_mul_of_dvd_right h 3))
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h 2) _)

theorem length_div : s.y ∣ length s A :=
  dvd_add (time_div s A _ (by simp [start,pause])) (by simp [pause])

def target (k : ℕ) := length s A / s.y * k * s.h * s.cb

theorem exact_fee (k : ℕ) : s.scale * target s A k = length s A * (k*s.L) := by
  calc
    _ = length s A / s.y * s.y * (k*(s.b*s.h)) := by unfold target Spec.scale Spec.y; ring
    _ = _ := by rw [Nat.div_mul_cancel (length_div s A),s.b_mul_h]

def path := (net s A).splitLine (width n)
theorem word : (path s A).Word s := (net_good s A).word

theorem identities : Nonempty (net s A).Id := by
  have l : 0+s.y ≤ length s A := by
    unfold length; have := pause_len s; omega
  exact ⟨idx s _ _ (r:=1) le_rfl (by omega) l false⟩

variable {s A} {S : Finset (Fin n)} {k : ℕ}

theorem prepared (a : Ready s k S A) (c : S.card=k) :
    ∃ p, (base s A).Packed p (k*s.L) 0 (length s A) := by
  obtain ⟨U,e,f⟩ := a (start s)
  have g := rest_route s 0 S
  rw [zero_add,c] at g
  have h := rest_route s (finish s A) U
  rw [e] at h
  have first := Route.join (initial s) (middle s A) g f le_rfl
  obtain ⟨p,b,_⟩ := Route.join ((initial s).join (middle s A))
    (rest_block s (finish s A)) first h le_rfl
  exact ⟨p,b⟩

theorem to_path (a : Ready s k S A) (c : S.card=k) :
    (path s A).PathYes s (k*s.L) (target s A k) := by
  obtain ⟨p,h⟩ := prepared a c
  let w : (net s A).Pick := Sum.elim p (fun _ => false)
  have y : (net s A).Packed w (k*s.L) 0 (length s A) := by
    constructor
    · intro t l r
      erw [level_plus]
      change (base s A).level p t + (tags s n (length s A) (mode (base s A) s)).level
        (fun _ => false) t = _
      rw [h.full _ l r]
      simp [level,eval]
    intro t l r i
    erw [starts_plus,stops_plus]
    have z (f : Job → ℕ) :
        (tags s n (length s A) (mode (base s A) s)).eval (fun _ => false) f = 0 := by
      simp [eval]
    unfold starts stops
    erw [z,add_zero,add_zero]
    exact h.bal t l r i
  obtain ⟨fit,b⟩ := ((net_good s A).packed_iff w).mp y
  rw [← exact_fee] at b
  exact ⟨w,((net_good s A).split_fit w).mp fit,Nat.le_of_mul_le_mul_left b s.scale_pos⟩

theorem extract {p : (net s A).Pick}
    (q : (path s A).Possible true p (k*s.L+s.b))
    (g : target s A k ≤ (path s A).value s p) :
    ∃ X Y, Visits s (k*s.L) A X Y := by
  have a := base_block s A
  have h : length s A * (k*s.L) ≤ s.scale * (net s A).gain s p := by
    rw [← exact_fee]
    exact Nat.mul_le_mul_left _ g
  have l : s.y+s.y ≤ start s := by unfold start;have := pause_len s; omega
  have r : finish s A+s.y+s.y ≤ length s A := by unfold length;have := pause_len s; omega
  have e := (middle s A).pos.le
  have b := readout a.street a.good (f:=p) q h l r e
  have f := b.first (rest_block s (finish s A)).good le_rfl le_rfl
  have m := f.last (initial s).good le_rfl le_rfl
  exact ⟨_,visits m⟩

end Twin.Calendar
