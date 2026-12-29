import Twin.TransferLP

namespace Twin.Calendar
open Net

structure Display (N : Net) (p : N.Pick) (n u v : ℕ) : Prop where
  track : (fold N).Tracks p n u v
  side : ∀ i, p i=true → direct n (N.job i)

variable {s : Spec} {n u v z w : ℕ} {D M : Row n} {N K : Net} {p : N.Pick} {q : K.Pick}

theorem fold_tracks (a : ((fold N).plus (fold K)).Tracks (Sum.elim p q) n u v) :
    (fold (N.plus K)).Tracks (Sum.elim p q) n u v := by
  have e (t c : ℕ) (i : (N.plus K).Id) :
      ((fold N).plus (fold K)).onTrack (Sum.elim p q) c t i ↔
       (fold (N.plus K)).onTrack (Sum.elim p q) c t i := by
    cases i <;> rfl
  constructor
  · rintro (i|i)
    · exact a.straight (.inl i)
    exact a.straight (.inr i)
  intro i t l r
  obtain ⟨k,j,h⟩ := a.one i t l r
  exact ⟨k,(e t _ k).mp j,fun w b => h w ((e t _ w).mpr b)⟩

theorem Display.join (a : Display N p n u v) (b : Display K q n v z)
    (l : Block s n N u v) (h : Block s n K v z) :
    Display (N.plus K) (Sum.elim p q) n u z := by
  have r := Tracks.join (fold_good l.good) (fold_good h.good) a.track b.track
  refine ⟨fold_tracks r,?_⟩
  rintro (i|i)
  · exact a.side i
  exact b.side i

theorem Display.ignore (a : Display N p n u v) (K : Net) :
    Display (N.plus K) (Sum.elim p (none K)) n u v := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro (i|i)
    · exact a.track.straight i
    intro h; contradiction
  · intro c t l r
    obtain ⟨i,h,e⟩ := a.track.one c t l r
    refine ⟨Sum.inl i,h,?_⟩
    rintro (j|j) b
    · exact congrArg Sum.inl (e j b)
    have : false=true := b.1
    contradiction
  rintro (i|i)
  · exact a.side i
  intro h; contradiction

def first (s : Spec) (u w : ℕ) (D M : Row n) : (slab s u w D M).Pick :=
  fun i => decide (i.2.1.val=0)

theorem slab_direct (i : (slab s u w D M).Id) :
    direct n ((slab s u w D M).job i) := ⟨i.1.val+1,by omega,i.1.isLt,rfl,rfl⟩

theorem slab_column (i : (slab s u w D M).Id) :
    ((fold (slab s u w D M)).job i).i=i.1.val+1 ∧
    ((fold (slab s u w D M)).job i).j=i.1.val+1 := by
  change (10*(i.1.val+1)+5)/10=i.1.val+1 ∧ (10*(i.1.val+1)+1)/10=i.1.val+1
  omega

theorem slab_display (a : ∀ i, Tiled s (D i) w) (b : ∀ i, 0 < M i) :
    Display (slab s u w D M) (first s u w D M) n u (u+w) := by
  refine ⟨⟨?_,?_⟩,fun i _ => slab_direct i⟩
  · intro i _
    obtain ⟨c,d⟩ := slab_column (s:=s) (D:=D) (M:=M) (u:=u) (w:=w) i
    exact ⟨d.trans c.symm,c.ge.trans' (Nat.succ_pos _),c.le.trans i.1.isLt⟩
  intro i t l h
  let L := s.time (D i)
  have lp : 0 < L := (a i).tick
  let j := (t-u)/L
  have je : j < w/L := by
    apply (Nat.div_lt_iff_lt_mul lp).mpr
    rw [Nat.div_mul_cancel (a i).times]
    omega
  have g : u+j*L ≤ t ∧ t < u+(j+1)*L := by
    have := Nat.div_mul_le_self (t-u) L
    have := (Nat.div_lt_iff_lt_mul lp).mp (show (t-u)/L < j+1 from Nat.lt_succ_self _)
    unfold j at *
    omega
  let x : (slab s u w D M).Id := ⟨i,⟨0,b i⟩,⟨j,je⟩⟩
  refine ⟨x,⟨by exact decide_eq_true rfl,(slab_column x).1,g⟩,?_⟩
  rintro ⟨k,p,y⟩ e
  have c := (slab_column (s:=s) (D:=D) (M:=M) (u:=u) (w:=w) ⟨k,p,y⟩).1.symm.trans e.2.1
  have eq : k=i := Fin.ext (Nat.succ.inj c)
  subst k
  have p0 : p.val=0 := of_decide_eq_true e.1
  have ty : u+y.val*L ≤ t ∧ t < u+(y.val+1)*L := e.2.2
  have yj : y.val=j := by
    rcases lt_trichotomy y.val j with v|v|v
    · have := Nat.mul_le_mul_right L (show y.val+1 ≤ j from v);omega
    · exact v
    have := Nat.mul_le_mul_right L (show j+1 ≤ y.val from v);omega
  have p1 : p = (⟨0,b i⟩ : Fin (M i)) := Fin.ext p0
  have y1 : y = (⟨j,je⟩ : Fin (w/L)) := Fin.ext yj
  subst p y
  rfl

end Twin.Calendar
