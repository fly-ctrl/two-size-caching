import Twin.RaysPair

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

variable {I : Type} [Fintype I] {L : Line I} {C U V : ℕ} {P : Prop} {r : Bool}

variable (reg : Region P s L C U V) (d : pays s r) {p : I → Bool} (f : L.Fits p C)

include reg d in
theorem offers :
    offer L s C U V 1 0 0 0 ∧ offer L s C U V 0 1 0 0 ∧
    (if r then offer L s C U V s.b 0 0 s.a else offer L s C U V 0 s.a s.b 0) ∧
    (P → offer L s C U V 0 0 0 0) := by
  obtain ⟨a,b,g,z⟩ := witnesses reg d
  have w := (reg s (.self s)).word
  refine ⟨recover w a (by simp [complete]) (by cases r <;> rfl),
    recover w b (by simp [complete]) (by cases r <;> rfl),?_,
    fun h => recover w (z h) (by simp [complete]) (by cases r <;> rfl)⟩
  cases r <;> simp only [Bool.false_eq_true,↓reduceIte]
  · exact recover w g (by simp [complete,mul_comm]) (by simp [minimum,high,low])
  exact recover w g (by simp [complete,mul_comm]) (by simp [minimum,high,low])

variable {j k l m : ℕ}

theorem totals.all (w : L.Word s) (h : totals L s U V j k l m p)
    (a : s.a=t.a) (b : s.b=t.b) :
    L.value t p+aim t j k=aim t U V+aim t l m := by
  have u : L.Word t := ⟨w.order,w.bound,w.unique,fun i => by rw [Spec.size,← a,← b];exact w.sizes i⟩
  have z (p q e f) : aim t p q+aim t e f=aim t (p+e) (q+f) := by unfold aim;ring
  rw [value_eq u,z,z,← a,← b,h.1,h.2]

theorem offer.once (w : L.Word s) (h : offer L s C U V j k l m) :
    ∃ p a,Physical L p C a ∧ (∀ b,w.input.Run b C (L.retain p) ∧
      w.input.Places b (L.retain p) C a) ∧
      ∀ t,s.a=t.a → s.b=t.b →
      L.value t p+aim t j k=aim t U V+aim t l m ∧
      w.input.cost t (L.retain p)+aim t U V+aim t l m=2*L.allFees t+aim t j k := by
  obtain ⟨p,a,b,q⟩ := h
  refine ⟨_,_,b,b.execute w,?_⟩
  intro t i n
  have r := q.all w i n
  have v : L.Word t := ⟨w.order,w.bound,w.unique,fun u => by rw [Spec.size,← i,← n];exact w.sizes u⟩
  have y := v.bill ((b.execute v true).1)
  rw [v.hits_retain] at y
  refine ⟨r,?_⟩
  change v.input.cost t (L.retain p)+aim t U V+aim t l m=_
  omega

end Axis

end

end Twin.Rays
