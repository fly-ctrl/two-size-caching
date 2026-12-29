import Twin.Offsets

namespace Twin.Calendar
open Net

def shifts (e : Job) := e.i%10 = 4
def synced (a b : Job) := a.l=b.l ∧ a.r=b.r
def steady (s : Spec) (a b : Job) :=
  (∀ t, on a t → on b t → (a.i=b.i ∨ shifts a ∨ shifts b) → synced a b) ∧
  (shifts a → shifts b → a.r ≤ b.l → a.r+s.y ≤ b.l)

def Orderly (s : Spec) (N : Net) := ∀ i j, steady s (N.job i) (N.job j)
def Early (s : Spec) (N : Net) (v : ℕ) := ∀ i, shifts (N.job i) → (N.job i).r+s.y ≤ v
structure Calm (s : Spec) (N : Net) (v : ℕ) : Prop where
  sync : Orderly s N
  endby : Early s N v

variable {s : Spec} {N M : Net} {n u v z : ℕ}

theorem steady_time {a b : Job} (d : a.r ≤ b.l) (_ha : a.l<a.r) (_hb : b.l<b.r)
    (e : shifts a → shifts b → a.r+s.y ≤ b.l) :
    steady s a b ∧ steady s b a := by
  unfold steady on
  have l : shifts b → shifts a → b.r ≤ a.l → b.r+s.y ≤ a.l := by
    intro _ _ _; omega
  constructor <;> constructor
  · intros; omega
  · exact fun x y _ => e x y
  · intros;omega
  · exact l

theorem Calm.attach (a : Calm s N v) (b : Calm s M z)
    (p : Block s n N u v) (q : Block s n M v z) : Calm s (N.plus M) z := by
  have cross (i j) := steady_time (((p.good.bounds i).2.2).trans (q.good.bounds j).1)
    (p.good.bounds i).2.1 (q.good.bounds j).2.1
    (fun x _ => (a.endby i x).trans (q.good.bounds j).1)
  constructor
  · rintro (i|i) (j|j)
    · exact a.sync i j
    · exact (cross i j).1
    · exact (cross j i).2
    exact b.sync i j
  rintro (i|i) h
  · exact (a.endby i h).trans q.pos.le
  exact b.endby i h

theorem fixed_space {a b : Job} (x : ¬ shifts a) (y : ¬ shifts b)
    (f : a.i=b.i → ∀ t, on a t → on b t → synced a b) : steady s a b :=
  ⟨fun t l g z => f (z.resolve_right (not_or.mpr ⟨x,y⟩)) t l g,fun w => (x w).elim⟩

theorem strip_it {c w d m : ℕ} (i : (strip s u w c d m).Id) :
    ((strip s u w c d m).job i).i=10*c+5 ∧ ¬ shifts ((strip s u w c d m).job i) ∧
    ∃ j, ((strip s u w c d m).job i).l=u+j*s.time d ∧
      ((strip s u w c d m).job i).r=u+(j+1)*s.time d :=
  ⟨rfl,by change ¬ (10*c+5)%10=4;omega, i.2.val,rfl,rfl⟩

theorem same_time {a b : Job} {u L t : ℕ}
    (h : ∃ i, a.l=u+i*L ∧ a.r=u+(i+1)*L)
    (g : ∃ j, b.l=u+j*L ∧ b.r=u+(j+1)*L)
    (x : on a t) (y : on b t) : synced a b := by
  obtain ⟨i,f,r⟩ := h
  obtain ⟨j,c,d⟩ := g
  unfold on at *
  rcases lt_trichotomy i j with e|rfl|e
  · have := Nat.mul_le_mul_right L (show i+1 ≤ j from e); omega
  · unfold synced; omega
  have := Nat.mul_le_mul_right L (show j+1 ≤ i from e); omega

theorem slab_calm {D M : Row n} {w : ℕ} : Calm s (slab s u w D M) v := by
  constructor
  · rintro ⟨i,k⟩ ⟨j,l⟩
    obtain ⟨a,b,c⟩ := strip_it (s:=s) (u:=u) (w:=w) (c:=i.val+1) (d:=D i) (m:=M i) k
    obtain ⟨f,g,h⟩ := strip_it (s:=s) (u:=u) (w:=w) (c:=j.val+1) (d:=D j) (m:=M j) l
    apply fixed_space b g
    intro e
    rw [a,f] at e
    have : i=j := Fin.ext (by omega)
    subst j
    exact fun _ => same_time c h
  rintro ⟨i,k⟩ h
  exact ((strip_it (s:=s) (u:=u) (w:=w) (c:=i.val+1) (d:=D i) (m:=M i) k).2.1 h).elim

end Twin.Calendar
