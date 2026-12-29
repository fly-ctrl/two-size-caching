import Twin.SeamBound

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Line
variable {I J : Type} [Fintype I] [Fintype J]
    {s : Spec} {L : Line I} {M : Line J} {n m C : ℕ}
variable {p : I → Bool} {a : I → ℕ} {i j : I} {e : I × Bool}

theorem Physical.lastLP (h : Physical L p C a) (w : L.Word s) (q : ∀ i,L.l i<n)
    {d : ℕ} (dC : d≤C) (addr : ∀ i,n≤L.r i → d≤a i) :
    LastLP L C n d (L.units p) := by
  refine ⟨(L.forced_binary p C).mpr h.valid,?_,?_⟩
  · let P : I → Prop := fun i => n≤L.r i ∧ p i=true
    have po (i j) (ne : i≠j) (b : P i) (c : P j) :
        Apart (a i) (L.size i) (a j) (L.size j) := by
      have e : n-1 < length I := by
        have := w.bound (i,true)
        have : n ≤ L.atTime (i,true) := b.1
        omega
      obtain ⟨t,z,_⟩ := w.covers _ e
      apply h.free t i j ne
      · right
        exact ⟨by rw [z];unfold active;have := q i;have := b.1;omega,b.2⟩
      right
      exact ⟨by rw [z];unfold active;have := q j;have := c.1;omega,c.2⟩
    have e := region h d dC (fun i => n≤L.r i ∧ p i=true) (fun i c => addr i c.1) po
    rw [show back L n (L.units p)=((∑ i,if n≤L.r i ∧ p i=true then L.size i else 0:ℕ):ℝ)
      from by
        rw [back,Nat.cast_sum]
        apply sum_congr rfl
        intro i _
        by_cases m : n≤L.r i <;> simp [Line.units,m]]
    exact_mod_cast e
  intro e k
  rw [bool_serve]
  exact_mod_cast counted h e d dC fun i g => addr i (k.trans (between w g).2)

variable {v : ℕ} {V U : Panel v} {F : Formula v}

theorem frontLP (s : Spec) (a : begins F) :
    FirstLP (body s F).path (capacity s v) (split s F) (s.L+s.a) (vector s F) :=
  ⟨(optimal s a).2.1.1,(initial_level a s).le,fun _ => front_cost a⟩

end
end Twin.Seam

