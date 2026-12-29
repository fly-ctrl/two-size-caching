import Twin.Spacing

namespace Twin.Calendar
open Net
variable {n u v r w c d m : ℕ} {s : Spec} {D M : Row n}

theorem add_strip (h : ∀ i : Fin n, c=i.val+1 → d=D i) :
    Calm s ((slab s u w D M).plus (strip s u w c d m)) v := by
  have b := slab_calm (s:=s) (D:=D) (M:=M) (u:=u) (w:=w) (v:=v)
  have cross (i : Fin n) (k : (strip s u w (i.val+1) (D i) (M i)).Id)
      (l : (strip s u w c d m).Id) :
      let a := (strip s u w (i.val+1) (D i) (M i)).job k
      let e := (strip s u w c d m).job l
      steady s a e ∧ steady s e a := by
    obtain ⟨j,x,f⟩ := strip_it k
    obtain ⟨z,y,g⟩ := strip_it l
    constructor
    · apply fixed_space x y
      intro e
      rw [j,z] at e
      have q := h i (by omega)
      subst d
      exact fun _ => same_time f g
    apply fixed_space y x
    intro e
    rw [j,z] at e
    have q := h i (by omega)
    subst d
    exact fun _ => same_time g f
  constructor
  · rintro (⟨i,k⟩|k) (⟨j,l⟩|l)
    · exact b.sync ⟨i,k⟩ ⟨j,l⟩
    · exact (cross i k l).1
    · exact (cross j l k).2
    have p := strip_it (s:=s) (u:=u) (w:=w) (c:=c) (d:=d) (m:=m) k
    have q := strip_it (s:=s) (u:=u) (w:=w) (c:=c) (d:=d) (m:=m) l
    exact fixed_space p.2.1 q.2.1 (fun _ _ => same_time p.2.2 q.2.2)
  rintro (i|i) f
  · exact b.endby i f
  exact ((strip_it (s:=s) (u:=u) (w:=w) (c:=c) (d:=d) (m:=m) i).2.1 f).elim

theorem moving_times (i : (moving s n r u).Id) :
    ((moving s n r u).job i).l=u ∧ ((moving s n r u).job i).r=u+s.x := by
  rcases i with ⟨j,k⟩|k
  · have x := s.hx
    have b : k.2.val < s.x/s.time s.a := k.2.isLt
    have e : s.x/s.time s.a=1 := by rw [s.time_a,Nat.div_self x]
    change u+k.2.val*s.time s.a=u ∧ u+(k.2.val+1)*s.time s.a=u+s.x
    have j0 : k.2.val=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (b.trans_eq e))
    simp only [j0,zero_mul,zero_add,one_mul,add_zero,s.time_a,and_self]
  have b : k.val < 1 := k.isLt
  change u+k.val*s.x=u ∧ u+(k.val+1)*s.x=u+s.x
  simp [show k.val=0 by omega]

theorem holding_still (i : (holding s n r u).Id) : ¬ shifts ((holding s n r u).job i) := by
  rcases i with ⟨j,k⟩|k
  · change ¬ (10*(j.val+1)+5)%10=4;omega
  change ¬ (10*r+5)%10=4;omega

theorem transfer_calm (l : 1 ≤ r) (g : r ≤ n) :
    Calm s (transfer s n r u) (u+segment s) := by
  have a := (moving_block (s:=s) (u:=u) l g).good
  have b := (holding_block (s:=s) (u:=u+s.x) l g).good
  have cross (i j) := steady_time (((a.bounds i).2.2).trans (b.bounds j).1)
    (a.bounds i).2.1 (b.bounds j).2.1 (s:=s) (fun _ f => (holding_still j f).elim)
  constructor
  · rintro (i|i) (j|j)
    · have x := moving_times i
      have y := moving_times j
      have := s.hx
      change steady s ((moving s n r u).job i) ((moving s n r u).job j)
      unfold steady synced; constructor <;> intros <;> omega
    · exact (cross i j).1
    · exact (cross j i).2
    have co : Calm s (holding s n r (u+s.x)) 0 := add_strip (fun _ _ => rfl)
    exact co.sync i j
  rintro (i|i) f
  · have h := (a.bounds i).2.2
    change ((moving s n r u).job i).r+s.y ≤ _
    have := hold_len s
    have := split_len s
    omega
  exact (holding_still i f).elim

variable (s) (u) (R : Finset (Fin n))

theorem stair_calm {q : ℕ} (b : q ≤ n) :
    Calm s (stair s R u q) (doneAt s u q) := by
  induction q with
  | zero => exact add_strip (fun i e => by omega)
  | succ q ih =>
    rw [stair,done_next]
    exact (ih (by omega)).attach (transfer_calm (by omega) (by omega))
      (stair_block _ _ _ (by omega)) (transfer_block (by omega) (by omega))

theorem cycle_calm : Calm s (cycle s u R) (nextDate s u R) :=
  Calm.attach slab_calm (stair_calm (u+pause s) s R (hops_le _)) (rest_block _ _)
    (stair_block _ _ _ (hops_le _))

theorem build_calm (A : Tests n) : Calm s (build s u A) (dates s u A) := by
  induction A generalizing u with
  | nil => exact slab_calm
  | cons M A ih =>
    exact (cycle_calm _ _ _).attach (ih _) (cycle_block _ _ _) (schedule _ _ _)

theorem base_calm (A : Tests n) : Calm s (base s A) (length s A) :=
  (Calm.attach slab_calm (build_calm (start s) s A) (initial s) (middle s A)).attach
    slab_calm ((initial s).join (middle s A)) (rest_block _ _)

end Twin.Calendar
