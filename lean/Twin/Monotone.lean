import Twin.Geometry

namespace Twin.Calendar
open Net
variable {N : Net} {s : Spec} {n T w : ℕ} {P : N.Id × Bool → ℕ}

theorem Drawing.fifo (d : Drawing N s w T P) (i j : N.Id)
    (g : s.time (N.job i).d ≤ s.time (N.job j).d)
    (h : (N.splitLine w).l i < (N.splitLine w).l j) :
    (N.splitLine w).r i < (N.splitLine w).r j := by
  have a := (d.order (i,false) (j,false)).mp h
  apply (d.order (i,true) (j,true)).mpr
  rw [d.times,d.times]
  exact Nat.add_lt_add_of_lt_of_le a (Nat.mul_le_mul_right _ g)

theorem per_size (s : Spec) (A : Tests n) (i j : (net s A).Id)
    (g : (path s A).size i = (path s A).size j)
    (h : (path s A).l i < (path s A).l j) :
    (path s A).r i < (path s A).r j := by
  obtain ⟨_,d⟩ := geometry s A
  exact d.fifo i j (congrArg s.time g).le h

theorem fifo (s : Spec) (A : Tests n) (e : s.b*s.ca=s.a*s.cb)
    (i j : (net s A).Id) (h : (path s A).l i < (path s A).l j) :
    (path s A).r i < (path s A).r j := by
  obtain ⟨_,d⟩ := geometry s A
  apply d.fifo _ _ _ h
  have eq : s.x=s.y := e
  simp [Spec.time,eq]

theorem strict_two (s : Spec) (A : Tests n) (i j k : (net s A).Id)
    (h : (path s A).l i < (path s A).l j)
    (g : (path s A).l j < (path s A).l k)
    (a : (path s A).r k < (path s A).r j) (b : (path s A).r j < (path s A).r i) :
    False := by
  have x := (word s A).sizes i
  have y := (word s A).sizes j
  have z := (word s A).sizes k
  have d : (path s A).size i ≠ (path s A).size j := fun e => asymm (per_size s A i j e h) b
  have f : (path s A).size j ≠ (path s A).size k := fun e => asymm (per_size s A j k e g) a
  have m : (path s A).size i ≠ (path s A).size k := fun e =>
    asymm (per_size s A i k e (h.trans g)) (a.trans b)
  unfold Spec.size at *
  omega

theorem before_of_slot (a : N.Good s w 0 T) (i j : N.Id × Bool)
    (d : day N i ≤ day N j) (g : slot N i < slot N j) : place N w i < place N w j := by
  rcases d.eq_or_lt with e|h
  · rcases lt_trichotomy (place N w i) (place N w j) with b|b|b
    · exact b
    · have y := a.word.unique b
      subst j;omega
    have := (place_cmp e.symm b).1; omega
  exact place_day a h

end Twin.Calendar
