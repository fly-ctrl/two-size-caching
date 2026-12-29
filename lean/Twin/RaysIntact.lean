import Twin.RaysFloor

namespace Twin.Rays
open Finset Capsule Row

variable {s : Spec} {v : ℕ} {V U : Panel v} {σ : Bool} {e : Triple v}

def Bot (s : Spec) (V : Panel v) := ∀ k,k≤v → 3*k*s.L≤pre V (2*k)
def Top (s : Spec) (V : Panel v) := ∀ k,k≤v → pre V (2*k)<3*k*s.L+s.L

theorem intact {x : Bits v} (q : tested s σ e V U) (u : Top s V) (f : Bot s U)
    (w : ∀ i,x i≠σ → wrong s σ i V U) : hit σ x e := by
  obtain ⟨M,X,N,Y,P,a,b,c⟩ := q
  have m : fixed s M := by
    intro k i
    have r : pre M (2*k)≤3*k*s.L :=
      a.down (.inr (by unfold Cols;omega)) (dvd_mul_left _ _) (u k i)
    have z := (a.closing.trans (b.next.trans c.next)) (2*k) (by omega)
    exact le_antisymm r ((f k i).trans z)
  have v' : fixed s U := by
    intro k i
    exact le_antisymm (((a.closing.trans (b.next.trans c.next)) (2*k)
      (by omega)).trans_eq (m k i)) (f k i)
  have g := a.closing.fix (b.next.trans c.next) m v'
  have h := b.next.fix c.next g v'
  by_contra! z
  have j l := w (e l) (fun k => z ⟨l,k⟩)
  exact select a b c (side_lt _ _ _) (side_lt _ _ _) (side_lt _ _ _) m
    (stuck a m g ((j 0).focus (.refl _) (b.next.trans c.next)))
    (planted b g h ((j 1).focus a.next c.next))
    (planted c h v' ((j 2).focus (a.next.trans b.next) (.refl _)))

theorem one {z j f D} (co : Nat.Coprime s.a s.b) (a : Filled s V)
    (u : Walk (test s σ z e j) (capacity s v) V U 0 f D) (b : D<limit s) :
    (D=0 ∨ bottom s≤D) ∧ f=0 ∧ Filled s U ∧ Floors s V U := by
  have d : s.L∣capacity s v := dvd_mul_left _ _
  obtain ⟨M,g,p,q,k,l,r⟩ := u.split
  have := wash_zero l d (by omega)
  subst p
  obtain ⟨h,rfl⟩ := l.packed
  obtain ⟨W,o,y,z',k',l',r'⟩ := r.split
  have := pure r' d (by omega)
  subst z'
  obtain ⟨lo,hi⟩ := Turn.loose co d l' (by omega)
  have done : f=0 := by
    obtain ⟨t,m,c,_,_,i⟩ := r'
    have h0 := c.tight ((plain s (Cols v) false false).good t)
    have := (plain s (Cols v) false false).positive
    rw [i,h0.full _ (by omega) (by omega),Nat.sub_self]
  obtain ⟨t,m,c,x,w,_⟩ := r'
  have h0 := c.tight ((plain s (Cols v) false false).good t)
  change (Plain.set s false false (wide (Cols v)) t).net.Pick at m
  have eq : U=(Plain.set s false false (wide (Cols v)) t).row m :=
    pre_ext fun r => (w r).symm.trans (Plain.stops _ _ _ _ _ _ _)
  have j0 : ∀ r,pre U r≤pre W r+o := by
    intro i
    rw [eq,← Plain.starts _ _ _ _ _ _ _ (.inl rfl)]
    exact x i
  refine ⟨by omega,done,?_,?_⟩
  · rw [eq]
    refine ⟨?_,Plain.upper _ _ _ _ _ _,fun i => (Plain.set _ _ _ _ _).row_dvd m i⟩
    have y := h0.full t le_rfl (Nat.lt_add_of_pos_right (Plain.takes s false))
    change (Plain.set s false false (wide (Cols v)) t).net.level m t=_ at y
    rw [Bundle.level] at y
    simpa [Plain.set,Plain.takes] using y
  intro r lt k g
  cases k with
  | zero => simp at g
  | succ k =>
    rw [Nat.succ_mul] at g ⊢
    have f := filter_drop a h (.inr (by unfold Cols;omega) : paths _ _ r)
      (dvd_mul_left s.L k) g
    exact (j0 r).trans_lt ((hi r).trans_le (Nat.add_le_add_right f _))

end Twin.Rays
