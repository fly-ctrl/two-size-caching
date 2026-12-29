import Twin.Vertex

/-!
For the paired guard transformation the forced-service polytope factors as
the path polytope times a box. Its optimum uses each guard in full.
-/
namespace Twin.Line
noncomputable section
open Classical
variable {I : Type} [Fintype I] (L : Line I)

def serveFrac (f : I → ℝ) (e : I × Bool) :=
  ∑ i, if i = e.1 then (L.size i:ℝ) else if L.active (L.atTime e) i then f i else 0

def forcedLP (C : ℕ) (f : I → ℝ) :=
  L.box f ∧ ∀ e, L.serveFrac f e ≤ C

theorem bool_serve (p : I → Bool) (e : I × Bool) :
    L.serveFrac (L.units p) e = (L.service true p e : ℝ) := by
  rw [serveFrac,service,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = e.1 <;> by_cases b : p i = true <;>
    by_cases v : L.active (L.atTime e) i <;> simp [h,b,v,units]

theorem forced_binary (p : I → Bool) (C : ℕ) :
    L.forcedLP C (L.units p) ↔ L.Possible true p C := by
  have b : L.box (L.units p) := by
    intro i
    unfold units
    split <;> simp
  simp only [forcedLP,b,true_and,bool_serve,Nat.cast_le,Possible]

variable {L} {s : Spec} (f : More I → ℝ)

theorem guard_frac (t : Fin (length I)) (b : Bool) :
    (L.pad s).serveFrac f (.inr t,b) = L.cut (f ∘ Sum.inl) t.val + s.b := by
  rw [serveFrac, Fintype.sum_sum_type, guard_time]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have e := active_old (L:=L) (s:=s) i t.val (if b then 2 else 1)
      (by split <;> omega)
    simp [e]
  · calc
      _ = ∑ j : Fin (length I), if j = t then (s.b:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases g : j = t
        · subst j
          simp [pad]
        have e : j.val ≠ t.val := fun h => g (Fin.ext h)
        have h : 3*t.val + (if b then 2 else 1) ≠ 3*j.val+1 := by split <;> omega
        simp [active_guard,h,g]
      _ = _ := by simp

theorem original_frac (a : L.Word s) (hf : (L.pad s).box f) (i : I) (b : Bool) :
    (L.pad s).serveFrac f (.inl i,b) ≤ L.cut (f ∘ Sum.inl) (L.atTime (i,b)) + s.b := by
  rw [serveFrac,Fintype.sum_sum_type,original_time]
  have e : ∀ j : Fin (length I), 3*L.atTime (i,b) ≠ 3*j.val+1 := by intro j; omega
  have safe : ∀ j : Fin (length I), ¬(L.pad s).active (3*L.atTime (i,b)) (.inr j) :=
    fun j h => e j ((active_guard _ _).mp h)
  simp only [safe, Sum.inr_ne_inl, ↓reduceIte, Finset.sum_const_zero, add_zero, Sum.inl.injEq]
  calc
    _ ≤ L.cut (f ∘ Sum.inl) (L.atTime (i,b)) +
        ∑ j : I, (if j = i then (s.b:ℝ) else 0) := by
      rw [cut, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      have g : (L.pad s).active (3*L.atTime (i,b)) (.inl j) ↔
          L.active (L.atTime (i,b)) j := active_old j _ 0 (by omega)
      have sz : (L.pad s).size (.inl j) = L.size j := rfl
      have d : (L.size j:ℝ) ≤ s.b := Nat.cast_le.mpr (s.small (a.sizes j))
      have pos := (hf (.inl j)).1
      simp only [g,sz,Function.comp_apply]
      by_cases h : j = i
      · rw [if_pos h, if_pos h]
        split <;> linarith
      · simp [h]
    _ = _ := by simp

variable {f} {C : ℕ}

theorem Word.product (a : L.Word s) :
    (L.pad s).forcedLP (C+s.b) f ↔
    L.LP C (f ∘ Sum.inl) ∧ (∀ t, 0 ≤ f (.inr t) ∧ f (.inr t) ≤ (s.b:ℝ)) := by
  constructor
  · rintro ⟨box,h⟩
    refine ⟨⟨fun i => box (.inl i),?_⟩,fun t => box (.inr t)⟩
    intro u
    by_cases lt : u < length I
    · specialize h (.inr ⟨u,lt⟩,false)
      rw [guard_frac,Nat.cast_add] at h
      exact le_of_add_le_add_right h
    have g (i : I) : ¬ L.active u i := fun hi => lt (hi.2.trans (a.bound (i,true)))
    simp [cut,g]
  · rintro ⟨⟨b,h⟩,g⟩
    have box : (L.pad s).box f := by
      rintro (i|u)
      · exact b i
      · exact g u
    refine ⟨box,?_⟩
    rintro ⟨i|u,d⟩
    · rw [Nat.cast_add]
      exact (original_frac f a box i d).trans (add_le_add_left (h _) _)
    · rw [guard_frac,Nat.cast_add]
      exact add_le_add_left (h _) _

def fill (s : Spec) (g : I → ℝ) : More I → ℝ :=
  Sum.elim g (fun _ => (s.b:ℝ))

theorem pad_profit (f : More I → ℝ) (s : Spec) (L : Line I) :
    (L.pad s).profit s f = L.profit s (f ∘ Sum.inl) +
      ∑ t : Fin (length I), f (.inr t) * (s.cb:ℝ) / (s.b:ℝ) := by
  rw [profit,Fintype.sum_sum_type]
  simp [pad,profit]

theorem Word.opt_pad (a : L.Word s) {g : I → ℝ} {Z : ℕ} (o : L.opt s (L.LP C) Z g) :
    (L.pad s).opt s ((L.pad s).forcedLP (C+s.b)) (Z + guardValue I s) (fill s g) := by
  obtain ⟨⟨b,vert⟩,value,upper⟩ := o
  have hb : 0 < (s.b:ℝ) := Nat.cast_pos.mpr s.hb
  have cnt : (∑ _ : Fin (length I), (s.cb:ℝ)) = (guardValue I s:ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp [guardValue]
  refine ⟨⟨a.product.mpr ⟨b,fun _ => ⟨hb.le,le_rfl⟩⟩,?_⟩,?_,?_⟩
  · intro y z hy hz m
    obtain ⟨ly,by'⟩ := a.product.mp hy
    obtain ⟨lz,bz⟩ := a.product.mp hz
    have h : y ∘ Sum.inl = g := vert _ _ ly lz (fun i => m (.inl i))
    funext j
    rcases j with i|t
    · exact congrFun h i
    · have l := (by' t).2
      have r := (bz t).2
      have e : y (.inr t) + z (.inr t) = (s.b:ℝ) + s.b := m (.inr t)
      change y (.inr t) = (s.b:ℝ)
      linarith
  · rw [pad_profit,Nat.cast_add]
    have agg : fill s g ∘ Sum.inl = g := rfl
    have gv (t : Fin (length I)) : fill s g (.inr t) = s.b := rfl
    simp only [agg,value,gv,mul_div_cancel_left₀ _ hb.ne',cnt]
  · intro y hy
    obtain ⟨ly,by'⟩ := a.product.mp hy
    rw [pad_profit,Nat.cast_add,← cnt]
    apply add_le_add (upper _ ly)
    apply Finset.sum_le_sum
    intro t _
    rw [div_le_iff₀ hb,mul_comm (s.cb:ℝ)]
    exact mul_le_mul_of_nonneg_right (by' t).2 (by positivity)

end
end Twin.Line
