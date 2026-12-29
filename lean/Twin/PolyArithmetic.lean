import Twin.PolyView

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

variable {f g n : D → ℕ} {p : D' → D}

theorem Easy.pull (a : Easy R f) (h : View R S p) : Easy S (fun i => f (p i)) := h a
theorem Easy.congr (a : Easy R f) (h : ∀ i, f i = g i) : Easy R g := (funext h : f=g) ▸ a
theorem num (R : D → Env) (k : ℕ) : Easy R (fun _ => k) := ⟨.lit k,fun _ => rfl⟩
theorem Easy.read (a : Easy R f) : Easy R (fun i => (R i).input (f i)) := by
  obtain ⟨t,v⟩ := a
  exact ⟨.read t,fun i => congrArg _ (v i)⟩
theorem Easy.bin (a : Easy R f) (b : Easy R g) (o : Op) :
    Easy R (fun i => o.apply (f i) (g i)) := by
  obtain ⟨t,v⟩ := a
  obtain ⟨u,w⟩ := b
  exact ⟨.bin o t u,fun i => congrArg₂ o.apply (v i) (w i)⟩
theorem Easy.add (a : Easy R f) (b : Easy R g) : Easy R (fun i => f i + g i) := a.bin b .add
theorem Easy.sub (a : Easy R f) (b : Easy R g) : Easy R (fun i => f i - g i) := a.bin b .sub
theorem Easy.mul (a : Easy R f) (b : Easy R g) : Easy R (fun i => f i * g i) := a.bin b .mul
theorem Easy.div (a : Easy R f) (b : Easy R g) : Easy R (fun i => f i / g i) := a.bin b .div
theorem Easy.mod (a : Easy R f) (b : Easy R g) : Easy R (fun i => f i % g i) := a.bin b .mod
theorem Easy.succ (a : Easy R f) : Easy R (fun i => (f i).succ) := a.add (num R 1)
theorem Easy.pow (a : Easy R f) (d : ℕ) : Easy R (fun i => f i ^ d) := by
  induction d with
  | zero => simpa using num R 1
  | succ d ih => simpa only [pow_succ] using ih.mul a

theorem Easy.sum (h : Easy R n) {v : ∀ x, Fin (n x) → ℕ}
    (b : Easy (next R n) (fun x => v x.1 x.2)) : Easy R (fun x => ∑ i, v x i) := by
  obtain ⟨t,u⟩ := h
  obtain ⟨s,w⟩ := b
  refine ⟨.loop t s, fun x => ?_⟩
  dsimp only [Term.val]
  have d := u x
  generalize t.val (R x)=m at *
  subst m
  exact sum_congr rfl fun i _ => w ⟨x,i⟩

theorem Easy.collect (h : Easy R n) {v : ∀ x, Fin (n x) → ℕ}
    (b : ∀ {T : Type} {V : T → Env} ⦃q : T → D⦄, View R V q →
      ∀ i : ∀ x, Fin (n (q x)), Easy V (fun x => (i x).val) →
        Easy V (fun x => v (q x) (i x))) : Easy R (fun x => ∑ i, v x i) :=
  h.sum (b (down R n) Sigma.snd (index R n))

end
end Twin.Poly

