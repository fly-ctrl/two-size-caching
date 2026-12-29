import Twin.SeamRail

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {N : Net} {s : Spec} {T C : ℕ} {p q : N.Pick}

theorem strict_span (s : Spec) (d : ℕ) : 0 < s.time d := by
  unfold Spec.time
  split
  · exact s.hx
  exact s.hy

theorem port (a : Regular s N T p) (h : 0<T) (f : ∀ t,t<T → N.level p t=C)
    (r : ∀ q,N.stops q T 0<2*s.L) :
    Port s (deck N s T) T (C+s.L) (keep s T p) := by
  refine ⟨h,deck_order a,?_,?_,?_,?_⟩
  · rintro (i|j)
    · exact a.spans i
    change j.1.val+1-j.1.val≤s.time s.b
    have := strict_span s s.b
    omega
  · rintro (i|j) h
    · exact (a.long i h).1
    exact (h rfl).elim
  · intro t ht
    unfold deck
    rw [Net.level_plus]
    exact congrArg₂ (·+·) (f t ht) (rail_level s ⟨t,ht⟩)
  intro v
  unfold deck
  rw [Net.stops_plus]
  have z : (rail s T).net.stops (v ∘ Sum.inr) T 0=0 := by
    apply Net.eval_zero
    intro j
    change (if j.1.val+1=T ∧ 1≤0 then s.b else 0)=0
    exact if_neg (by omega)
  rw [z,add_zero]
  exact r _

theorem gain_add {M : Net} (s : Spec) (v : (N.plus M).Pick) :
    (N.plus M).gain s v=N.gain s (v ∘ Sum.inl)+M.gain s (v ∘ Sum.inr) :=
  Net.eval_plus v _

theorem keep_gain {δ : ℕ} (h : N.gain s q+δ=N.gain s p) :
    (deck N s T).gain s (keep s T q)+δ=(deck N s T).gain s (keep s T p) := by
  unfold deck
  rw [gain_add,gain_add,add_right_comm]
  exact congrArg (· + (rail s T).net.gain s (Gap.all _)) h

def overlap (N : Net) (t : ℕ) (i : N.Id) := (N.job i).l ≤ t ∧ t < (N.job i).r

structure Layout (N : Net) (p : N.Pick) (T C d : ℕ) (f : N.Id → ℕ) : Prop where
  cell : ∀ i,p i=true → (N.job i).d ∣ f i ∧ f i+(N.job i).d≤C
  free : ∀ t i j,i≠j → p i=true → p j=true → overlap N t i → overlap N t j →
    Apart (f i) (N.job i).d (f j) (N.job j).d
  late : ∀ i,p i=true → (N.job i).r=T → 0<(N.job i).j → d≤f i

theorem rolling (a : Regular s N T p) {i j : (deck N s T).Id} {e}
    (x : atEvent ((deck N s T).splitLine 3) (keep s T p) e i)
    (y : atEvent ((deck N s T).splitLine 3) (keep s T p) e j) :
    ((deck N s T).job i).l < ((deck N s T).job j).r := by
  have w := (deck_order a).word
  have u := ((deck_order a).cross i j).mp (Line.shared w (between w x) (between w y))
  have c : 2 ≤ ((deck N s T).job i).i := by
    cases i with
    | inl i => exact (a.columns i).1.ge
    | inr j => exact Nat.le_succ _
  have d : ((deck N s T).job j).j ≤ 2 := by
    cases j with
    | inl i => exact (a.columns i).2
    | inr j => exact Nat.le_succ _
  omega

end
end Twin.Seam
