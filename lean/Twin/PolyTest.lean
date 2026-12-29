import Twin.PolyArithmetic

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

def Fast (R : D → Env) (P : D → Prop) := ∃ t : Term, ∀ x, t.val (R x) = 0 ↔ P x

variable {P Q : D → Prop} {f g n : D → ℕ}
theorem Fast.pull {p : D' → D} (a : Fast R P) (h : View R S p) :
    Fast S (fun i => P (p i)) := by
  obtain ⟨t,v⟩ := a
  obtain ⟨u,w⟩ := h (show Easy R (fun i => t.val (R i)) from ⟨t,fun _ => rfl⟩)
  exact ⟨u,fun i => (congrArg (· = 0) (w i)).to_iff.trans (v (p i))⟩
theorem Fast.congr (a : Fast R P) (h : ∀ i, P i ↔ Q i) : Fast R Q :=
  (funext fun i => propext (h i) : P=Q) ▸ a
theorem Easy.zero (a : Easy R f) : Fast R (fun i => f i=0) := by
  obtain ⟨t,v⟩ := a
  exact ⟨t,fun i => (congrArg (· = 0) (v i)).to_iff⟩
theorem Easy.le (a : Easy R f) (b : Easy R g) : Fast R (fun i => f i≤g i) :=
  (a.sub b).zero.congr fun _ => Nat.sub_eq_zero_iff_le
theorem Easy.lt (a : Easy R f) (b : Easy R g) : Fast R (fun i => f i<g i) := a.succ.le b
theorem Fast.ite (u : Fast R P) [∀ i, Decidable (P i)] (a : Easy R f) (b : Easy R g) :
    Easy R (fun i => if P i then f i else g i) := by
  obtain ⟨c,z⟩ := u
  obtain ⟨t,v⟩ := a
  obtain ⟨s,w⟩ := b
  refine ⟨.cond c t s, fun i => ?_⟩
  simp only [Term.val,z i,v i,w i]
theorem Fast.bit (h : Fast R P) [∀ i, Decidable (P i)] :
    Easy R (fun i => if P i then 1 else 0) := h.ite (num R 1) (num R 0)
theorem Fast.not (u : Fast R P) : Fast R (fun i => ¬P i) := by
  classical
  exact u.bit.zero.congr fun i => by simp
theorem Fast.and (u : Fast R P) (a : Fast R Q) : Fast R (fun i => P i ∧ Q i) := by
  classical
  exact (u.not.bit.add a.not.bit).zero.congr fun i => by simp
theorem Fast.or (u : Fast R P) (a : Fast R Q) : Fast R (fun i => P i ∨ Q i) :=
  (u.not.and a.not).not.congr fun _ => by tauto
theorem Fast.imp (u : Fast R P) (a : Fast R Q) : Fast R (fun i => P i → Q i) :=
  (u.not.or a).congr fun _ => by tauto
theorem Fast.iff (u : Fast R P) (a : Fast R Q) : Fast R (fun i => P i ↔ Q i) :=
  ((u.imp a).and (a.imp u)).congr fun _ => by tauto
theorem Easy.eq (a : Easy R f) (b : Easy R g) : Fast R (fun i => f i=g i) :=
  ((a.le b).and (b.le a)).congr fun _ => le_antisymm_iff.symm
theorem Easy.ne (a : Easy R f) (b : Easy R g) : Fast R (fun i => f i≠g i) :=
  (a.eq b).not

theorem Fast.select (u : Fast R P) [∀ i, Decidable (P i)] {V W : D → Prop}
    (a : Fast R V) (b : Fast R W) : Fast R (fun i => if P i then V i else W i) :=
  ((u.imp a).and (u.not.imp b)).congr fun i => by split <;> tauto
theorem test (R : D → Env) (P : Prop) : Fast R (fun _ => P) := by
  classical
  exact (num R (if P then 0 else 1)).zero.congr fun _ => by simp

theorem Easy.all (h : Easy R n) {v : ∀ x, Fin (n x) → Prop}
    (b : ∀ {T : Type} {V : T → Env} ⦃q : T → D⦄, View R V q →
      ∀ i : ∀ x, Fin (n (q x)), Easy V (fun x => (i x).val) →
        Fast V (fun x => v (q x) (i x))) : Fast R (fun x => ∀ i, v x i) := by
  classical
  apply Fast.congr (Easy.zero (h.sum (v:=fun x i => if ¬ v x i then 1 else 0)
    (b (down R n) Sigma.snd (index R n)).not.bit))
  intro i
  simp
theorem Easy.any (h : Easy R n) {v : ∀ x, Fin (n x) → Prop}
    (b : ∀ {T : Type} {V : T → Env} ⦃q : T → D⦄, View R V q →
      ∀ i : ∀ x, Fin (n (q x)), Easy V (fun x => (i x).val) →
        Fast V (fun x => v (q x) (i x))) : Fast R (fun x => ∃ i, v x i) :=
  (h.all (v:=fun x i => ¬v x i) fun h i hi => (b h i hi).not).not.congr fun x => by simp

end
end Twin.Poly
