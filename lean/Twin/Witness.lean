import Twin.CrossDay

namespace Twin.Calendar
open Net Finset
variable (N : Net)

def offer (r t : ℕ) := landed N (fun _ => true) r t

def mode (s : Spec) (r t : ℕ) :=
  if 0 < offer N r t then 2
  else if ∃ j : Fin (t+1), t < j.val+s.y ∧ 0 < offer N r j.val then 0 else 8

/-- Interface for projection to any contiguous fragment of the street. -/
structure Observed (s : Spec) (n C : ℕ) (N : Net) (p : N.Pick) (H : ℕ → Log)
    (u v : ℕ) : Prop where
  plain : ∀ r, 1 ≤ r → r ≤ n → ∀ t, u+s.y ≤ t → t < v →
    (∀ j, t < j+s.y → j ≤ t → offer N r j = 0) → (H r).ordinary s.y t
  reset : ∀ r, 1 ≤ r → r ≤ n → ∀ t, u+s.y ≤ t → t < v →
    (H r).z t ≤ (H r).z (t-1) + (H r).e (t-s.y) + offer N r t
  div : ∀ r t, s.b ∣ (H r).p t ∧ s.b ∣ (H r).e t
  top : ∀ r t, u ≤ t → t < v → (H r).z t ≤ C
  zero : ∀ t, (H 0).z t = 0
  quant : ∀ r t, u ≤ t → t < v → s.b ∣ front N p r t → s.b ∣ (H r).z t
  clean : ∀ t, u ≤ t → t < v →
    (∀ r, 1 ≤ r → r ≤ n → ∀ j, t < j+s.y → j ≤ t → (H r).e j = 0) →
    N.level p t = C ∧ ∀ r, (H r).z t = front N p r t

variable {s : Spec} {n T r t C u v : ℕ} {m : Mode} {N} {M : Net}

theorem mode_regular (a : ∀ j, t < j+s.y → j ≤ t → offer N r j = 0) :
    ordinary (mode N s) r t := by
  have ne : ¬ ∃ j : Fin (t+1), t < j.val+s.y ∧ 0 < offer N r j.val := by
    rintro ⟨j,l,h⟩
    rw [a j.val l (Nat.le_of_lt_succ j.isLt)] at h
    omega
  simp [ordinary,mode,ne,a t (by have := s.hy;omega) le_rfl]

theorem mode_tail (s : Spec) (a : ∀ i, Street n (N.job i)) (t : ℕ) :
    ordinary (mode N s) (n+1) t := by
  apply mode_regular
  intro j _ _
  unfold offer landed
  apply eval_zero
  intro i
  rcases a i with ⟨x,_,_,_,e⟩|⟨x,_,_,_,e⟩ <;> split <;> omega

theorem front_zero (a : ∀ i, Way s n m (N.job i)) (p : N.Pick) (t : ℕ) :
    front N p 0 t = 0 := by
  apply eval_zero
  intro i
  rcases a i with ((⟨x,_,_,e,_⟩|⟨x,_,_,e,_⟩)|⟨x,j,w,_,_,e⟩)
  · split <;> omega
  · split <;> omega
  rw [e]
  simp only [tagJob]; apply if_neg; omega

theorem front_top (p : N.Pick) (r t : ℕ) : front N p r t ≤ N.level p t := by
  unfold front level eval
  apply sum_le_sum
  intro i _
  dsimp only
  split_ifs <;> omega

theorem landed_le (p : N.Pick) (r t : ℕ) : landed N p r t ≤ offer N r t := by
  unfold offer landed eval
  apply sum_le_sum
  intro i _
  cases h : p i <;> simp

theorem fresh_landing (p : (cover s n T m N).Pick) (r t : ℕ) :
    landed (cover s n T m N) p r t ≤ offer N r t := by
  have e : landed (tags s n T m) (p ∘ Sum.inr) r t = 0 := by
    apply eval_zero
    rintro ⟨⟨i,j⟩,z⟩
    have g := old_range m (i.val+1) (j.val+s.y) z
    apply if_neg
    change ¬ (_ ∧ 10*(i.val+1)+old m (i.val+1) (j.val+s.y) z=10*r+3)
    split at g <;> omega
  unfold cover at p ⊢
  unfold landed at *
  rw [eval_plus]
  erw [e,add_zero]
  exact landed_le _ _ _

theorem front_plus (p : (N.plus M).Pick) (r t : ℕ) :
    front (N.plus M) p r t = front N (p ∘ Sum.inl) r t + front M (p ∘ Sum.inr) r t :=
  eval_plus _ _

theorem quantized (p : (cover s n T m N).Pick) (r t : ℕ)
    (h : s.b ∣ front N (p ∘ Sum.inl) r t) : s.b ∣ front (cover s n T m N) p r t := by
  unfold cover at p ⊢
  rw [front_plus]
  apply dvd_add h
  apply dvd_sum
  intro i _
  dsimp only
  split_ifs <;> first | exact dvd_refl _ | exact dvd_zero _

theorem pay_le {p : N.Pick} (i : N.Id) (z : Bool)
    (d : (N.job i).l = t) (a : (N.job i).i = 10*r+bit z) :
    N.paid p i ≤ pair N p r t := by
  have b : N.paid p i ≤ mark N p r t z := by
    unfold mark eval
    apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
    simp [paid,d,a]
  unfold pair
  cases z <;> omega

theorem clean_tags (p : (cover s n T m N).Pick)
    (z : ∀ r, 1 ≤ r → r ≤ n+1 → ∀ j, t < j+s.y → j ≤ t →
      pair (cover s n T m N) p r j = 0) :
    (tags s n T m).level (p ∘ Sum.inr) t = 0 := by
  apply sum_eq_zero
  rintro ⟨⟨i,j⟩,w⟩ _
  change (if p (.inr ((i,j),w)) then
    (if j.val ≤ t ∧ t < j.val+s.y then s.b else 0) else 0) = 0
  split_ifs
  all_goals try rfl
  next a b =>
    have g := pay_le (p:=p) (Sum.inr ((i,j),w)) w (r:=i.val+1) (t:=j.val) rfl rfl
    unfold paid at g
    rw [if_pos a,z _ (by omega) (by omega) _ b.2 b.1] at g
    exact Nat.eq_zero_of_le_zero g

end Twin.Calendar
