import Twin.CapsuleBacking

namespace Twin.Capsule
open Finset Row

def each (s : Spec) (c : Bool) := if c then s.a else s.b
def pieces (s : Spec) (c : Bool) := if c then s.m else s.h

theorem each_size (s : Spec) (c : Bool) : s.size (each s c) := by
  cases c
  · exact .inr rfl
  exact .inl rfl

theorem each_pieces (s : Spec) (c : Bool) : each s c * pieces s c = s.L := by
  cases c <;> simp [each,pieces]

def move {n : ℕ} (delay : Bool) (i : Fin n) :=
  if delay=true ∧ n-3≤i.val then i.val+4 else i.val+1

namespace Plain
variable {n : ℕ} (s : Spec) (c z : Bool) (W : Row n)

def set (t : ℕ) : Bundle n :=
  ⟨fun i => W i*pieces s c,fun i => ⟨t,move z i,t+s.time (each s c),i.val+1,each s c⟩⟩

theorem takes : 0<s.time (each s c) := by
  cases c
  · simpa [each] using s.hy
  simpa [each] using s.hx

theorem valid (t) : (set s c z W t).net.Good s (n+3) t (t+s.time (each s c)) := by
  apply Bundle.good
  · intro i
    simp [set,takes]
  · intro i
    simp only [set,move]
    split <;> omega
  · intro i
    exact each_size _ _
  intro i
  simp [set]

theorem stops (t) (p : (set s c z W t).Pick) (r) :
    (set s c z W t).net.stops p (t+s.time (each s c)) r =
    pre ((set s c z W t).row p) r := by
  rw [Bundle.stops]
  simp [set,pre,Nat.succ_le_iff]

def slab : Block s n where
  duration := s.time (each s c)
  positive := takes _ _
  out t := Copy.group (set s c z W t)
  good := valid _ _ _ _
  close t p := ⟨_,stops s c z W t p⟩

theorem starts (t) (p : (set s c z W t).Pick) (r) (g : z=false ∨ r≤n-3) :
    (set s c z W t).net.starts p t r = pre ((set s c z W t).row p) r := by
  rw [Bundle.starts,pre]
  apply sum_congr rfl
  intro i _
  have a : move z i ≤ r ↔ i.val<r := by
    unfold move
    split <;> grind
  simp only [show (set s c z W t).task i = ⟨t,move z i,t+s.time (each s c),
    i.val+1,each s c⟩ from rfl,true_and,a]

theorem upper (t) (p : (set s c z W t).Pick) (i) :
    (set s c z W t).row p i ≤ W i*s.L := by
  refine ((set s c z W t).row_le p i).trans_eq ?_
  change each s c * (W i * pieces s c) = _
  rw [mul_left_comm,each_pieces]

def state (s : Spec) (c : Bool) (C : ℕ) (W V : Row n) :=
  (∑ v,V v)=C ∧ (∀ i,V i≤W i*s.L) ∧ ∀ i,each s c ∣ V i

variable {s c z W} {C : ℕ} {V U : Row n}

theorem read (h : (slab s c z W).Run C V U) :
    state s c C W U ∧ ∀ r,z=false ∨ r≤n-3 → pre U r ≤ pre V r := by
  obtain ⟨t,p,g,a,b⟩ := h
  simp only [slab,Copy.group] at p g a b
  have d : U=(set s c z W t).row p :=
    pre_ext fun r => (b r).symm.trans (stops s c z W t p r)
  subst U
  refine ⟨⟨?_,upper _ _ _ _ _ _,fun i => (set s c z W t).row_dvd p i⟩,?_⟩
  · have f := g.full t le_rfl (Nat.lt_add_of_pos_right (takes s c))
    rw [Bundle.level] at f
    simpa [set,takes] using f
  intro r q
  rw [← starts _ _ _ _ _ _ _ q]
  exact a r
end Plain

end Twin.Capsule
