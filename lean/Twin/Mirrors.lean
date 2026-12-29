import Twin.Chain

/-!
Order in both directions fixes the shared layer. Fresh layers always have
later positions, regardless of which vertex is chosen.
-/
namespace Twin.Chain
variable {v k : ℕ} {C : Chain k v} {s : Spec} {r t : ℕ}

theorem unclipped (h : t < r) (b : Bool) :
    min r (bank t b) = bank t b :=
  min_eq_right ((bounds t b).2.trans h)

theorem rightward (s : Spec) (h : t+1 < r)
    (X : ℕ → Fin k → Fin v) (i : Slot k) :
    position s r t i (X (bank t i.1.2) i.1.1) ≤
    position s r (t+1) i (X (bank (t+1) i.1.2) i.1.1) := by
  rw [Fin.le_def]
  apply Nat.add_le_add_left
  unfold offset
  rw [unclipped h,unclipped (by omega : t < r)]
  have le := (bounds t i.1.2).2.trans (bounds (t+1) i.1.2).1
  rcases le.eq_or_lt with e|l
  · rw [e]
  · exact (Rank.radix l (width_lt _ _ _)).le

theorem realize (s : Spec) (h : C.Clique r) : (C.layout s r).Walk r := by
  obtain ⟨X,whereAt,ok⟩ := h
  let f := fun (t : ℕ) (i : Slot k) => X (bank t i.1.2) i.1.1
  refine ⟨f,?_,fun _ lt i => rightward s lt X i⟩
  intro t lt i j _
  change C.allowed t i (f t i) j (f t j) = true
  rw [allowed,decide_eq_true_iff]
  obtain ⟨il,iu⟩ := bounds t i.1.2
  obtain ⟨jl,ju⟩ := bounds t j.1.2
  refine ⟨whereAt _ (iu.trans lt) _,whereAt _ (ju.trans lt) _,?_⟩
  split
  · next e => simp [f,e]
  · next ne =>
      apply ok t lt _ il iu _ jl ju
      intro e
      exact ne (Prod.ext (congrArg Prod.snd e) (banks_distinct (congrArg Prod.fst e)))

theorem pair {f : Slot k → Fin v} (h : (C.layout s r).Valid t f)
    (i j : Slot k) (ne : i ≠ j) :
    C.eligible t i.1 (f i) ∧ C.eligible t j.1 (f j) ∧
    (if i.1 = j.1 then f i = f j else C.link (f i) (f j) = true) :=
  of_decide_eq_true (h i j ne)

theorem both {f : Slot k → Fin v} (h : (C.layout s r).Valid t f) (i : Cell k) :
    C.eligible t i (f (i,false)) ∧ f (i,false) = f (i,true) := by
  have a := pair h (i,false) (i,true) (by simp)
  exact ⟨a.1,by simpa using a.2.2⟩

theorem same_side {x y : Fin v} {b d : Bool} {i : Fin k}
    (h : t+1 < r) (e : bank t b = bank (t+1) b)
    (m : position s r t ((i,b),d) x ≤ position s r (t+1) ((i,b),d) y) :
    side d x ≤ side d y := by
  rw [Fin.le_def] at m
  have l := Nat.le_of_add_le_add_left m
  simp only [offset,unclipped h,e,add_le_add_iff_left] at l
  exact l

theorem fixed {f g : Slot k → Fin v}
    (h : t+1 < r) (a : (C.layout s r).Valid t f) (b : (C.layout s r).Valid (t+1) g)
    (go : ∀ i, (C.layout s r).loc t i (f i) ≤ (C.layout s r).loc (t+1) i (g i))
    (i : Fin k) :
    f ((i,parity (t+1)),false) = g ((i,parity (t+1)),false) := by
  let j := (i,parity (t+1))
  have e : bank t j.2 = bank (t+1) j.2 := by simp [j]
  have x := same_side (i:=i) (s:=s) (d:=false) h e (go (j,false))
  have y := same_side (i:=i) (s:=s) (d:=true) h e (go (j,true))
  rw [← (both a j).2,← (both b j).2] at y
  change f (j,false) = g (j,false)
  simp only [side,Bool.false_eq_true,if_false,if_true] at x y
  omega

end Twin.Chain
