import Twin.Snapshot

namespace Twin.Calendar
open Row Sequence
variable {n k C r : ℕ} {s : Spec} {V W X Y : Row n} {A B : Tests n}

theorem to_prefix (h : sums W ≤ sums V) : below V W := by
  intro u
  by_cases g : u < n+1
  · cases u with
    | zero => simp
    | succ u => exact h ⟨u,by omega⟩
  rw [pre_end W (by omega),pre_end V (by omega)]
  by_cases e : n = 0
  · subst n; simp
  have b := h ⟨n-1,by omega⟩
  change pre W (n-1+1) ≤ pre V (n-1+1) at b
  rw [Nat.sub_add_cancel (by omega)] at b
  exact b

theorem Check.decode (a : Check s (k*s.L) ∅ X X) :
    ∃ S : Finset (Fin n), S.card = k ∧ X = sums (Row.mark s S) := by
  obtain ⟨Z,q,l,h⟩ := a.fixed rfl
  have e : X = sums Z := le_antisymm (fun i => by simpa using h i) l
  obtain ⟨w,b⟩ := q.blank rfl
  have div : ∀ i, s.b ∣ Z i := by
    have d := a.before.div
    rw [e] at d
    intro i
    have p := d i
    change s.b ∣ pre Z (i.val+1) at p
    rw [pre_step] at p
    refine (Nat.dvd_add_iff_right ?_).mpr p
    by_cases g : i.val = 0
    · simp [g]
    have u := d ⟨i.val-1,by omega⟩
    change s.b ∣ pre Z (i.val-1+1) at u
    rw [Nat.sub_add_cancel (by omega)] at u
    exact u
  have pt : State s (k*s.L) Z := ⟨w,fun i => (b i).2,div⟩
  obtain ⟨S,c,rfl⟩ := pt.decode (fun i => (b i).1)
  exact ⟨S,c,e⟩

theorem Check.no_pair {i j : Fin n} (ij : i < j) (a : Check s C {i,j} (sums V) (sums V))
    (dv : ∀ i, s.b ∣ V i) (hi : V i = s.L) (hj : V j = s.L) : False := by
  obtain ⟨Z,q,l,h⟩ := a.fixed rfl
  have low := to_prefix l
  have up (r : ℕ) (b : r ≤ n) : pre V r ≤ pre Z r + s.a := by
    cases r with
    | zero => simp
    | succ r =>
      have u := h ⟨r,by omega⟩
      simp only [sums] at u
      split at u <;> omega
  have keep (r : ℕ) (hr : i.val+1 ≤ r) (gr : r ≤ j.val) : pre Z r + s.a ≤ pre V r := by
    induction r, hr using Nat.le_induction with
    | base =>
      rw [pre_step,pre_step]
      have := q.marked i (by simp)
      have := low i.val
      omega
    | succ r hr ih =>
      let v : Fin n := ⟨r, by omega⟩
      have hn : v ∉ ({i,j} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have hv : v.val = r := rfl
        omega
      have hz := q.ordinary (by simp) v hn
      have now := low (v.val+1)
      rw [pre_step, pre_step] at now
      change pre Z (v.val+1) + s.a ≤ pre V (v.val+1)
      rw [pre_step, pre_step]
      exact Gate.keep_gap (dv v) hz s.hab (ih (by omega)) now (up r (by omega))
  have start := keep j.val ij le_rfl
  have last := q.marked j (by simp)
  have e := up (j.val+1) j.isLt
  rw [pre_step,pre_step] at e
  have := s.ha
  omega

def Visits (s : Spec) (C : ℕ) : Tests n → Row n → Row n → Prop
  | [], X, Y => Point s C X ∧ X = Y
  | M::A, X, Y => ∃ Z, Check s C M X Z ∧ Visits s C A Z Y

namespace Visits
theorem nil (p : Point s C X) : Visits s C [] X X := ⟨p,rfl⟩
theorem cons {M : Finset (Fin n)} {Z : Row n} (c : Check s C M X Z) (q : Visits s C A Z Y) :
    Visits s C (M::A) X Y := ⟨Z,c,q⟩

theorem start (a : Visits s C A X Y) : Point s C X := by
  cases A with
  | nil => rw [Visits] at a; exact a.1
  | cons _ _ =>
    rw [Visits] at a
    obtain ⟨_,c,_⟩ := a
    exact c.before

theorem finish (a : Visits s C A X Y) : Point s C Y := by
  induction A generalizing X with
  | nil => rw [Visits] at a; exact a.2 ▸ a.1
  | cons _ _ ih =>
    rw [Visits] at a
    obtain ⟨_,_,b⟩ := a
    exact ih b

theorem mono (a : Visits s C A X Y) : Y ≤ X := by
  induction A generalizing X with
  | nil => rw [Visits] at a;exact a.2.ge
  | cons _ _ ih =>
    rw [Visits] at a
    obtain ⟨_,c,b⟩ := a
    exact (ih b).trans c.mono

theorem split (a : Visits s C (A ++ B) X Y) :
    ∃ U, Visits s C A X U ∧ Visits s C B U Y := by
  induction A generalizing X with
  | nil => exact ⟨X,.nil a.start,a⟩
  | cons M A ih =>
    rw [List.cons_append,Visits] at a
    obtain ⟨_,c,q⟩ := a
    obtain ⟨U,w,b⟩ := ih q
    exact ⟨U,.cons c w,b⟩

theorem fixed {M : Finset (Fin n)} (a : Visits s C A X X) (b : M ∈ A) :
    Check s C M X X := by
  induction A generalizing X with
  | nil => simp at b
  | cons M' A ih =>
    rw [Visits] at a
    obtain ⟨U,c,q⟩ := a
    have e := le_antisymm c.mono q.mono
    subst U
    rcases List.mem_cons.mp b with rfl|g
    · exact c
    exact ih q g

theorem stable (a : Visits s C (copies A r) X Y) (d : (∑ i, X i) < r*s.b) :
    ∃ U, U ≤ X ∧ Visits s C A U U ∧ Y ≤ U := by
  induction r generalizing X with
  | zero => simp at d
  | succ r ih =>
    rw [copies] at a
    obtain ⟨W,l,h⟩ := a.split
    by_cases e : (∑ i, X i) = ∑ i, W i
    · have eq : W = X := funext fun i =>
        (Finset.sum_eq_sum_iff_of_le (fun j _ => l.mono j)).mp e.symm i (Finset.mem_univ _)
      subst W
      exact ⟨X,le_rfl,l,h.mono⟩
    have u : (∑ i, W i) < r*s.b := by
      have g := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => l.mono i)
      have f := Finset.dvd_sum (s:=Finset.univ) (fun i _ => l.start.div i)
      have b := Finset.dvd_sum (s:=Finset.univ) (fun i _ => l.finish.div i)
      have := s.hb
      rw [Nat.add_mul,one_mul] at d
      by_contra! z
      have := Row.round f b (a:=s.b-1) (by omega) (by omega)
      omega
    obtain ⟨U,le,q,h'⟩ := ih h u
    exact ⟨U,le.trans l.mono,q,h'⟩

theorem solve {G : Graph n} (a : Visits s (k*s.L) (Reduction.tests s G k) X Y) :
    ∃ S : Finset (Fin n), S.card = k ∧ G.Free S ∧
      sums (Row.mark s S) ≤ X ∧ Y ≤ sums (Row.mark s S) := by
  have g : (∑ i, X i) ≤ n*(k*s.L) := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => a.start.cap i)
  have eq : rounds s n k * s.b = n * (k * s.L) + s.b := by
    unfold rounds
    calc
      _ = n * (k * (s.b * s.h)) + s.b := by ring
      _ = _ := by rw [s.b_mul_h]
  obtain ⟨U,l,q,h⟩ := stable a (by have := s.hb;omega)
  obtain ⟨S,c,rfl⟩ := (q.fixed List.mem_cons_self).decode
  refine ⟨S,c,?_,l,h⟩
  intro i j ij e hi hj
  have w := q.fixed ((G.agenda_mem {i,j}).mpr (.inr ⟨i,j,ij,e,rfl⟩))
  exact w.no_pair ij (mark_state (s:=s) (S:=S) rfl).step
    (by simp [Row.mark,hi]) (by simp [Row.mark,hj])

end Visits
end Twin.Calendar
