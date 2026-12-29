import Twin.RelayRoll

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}


def group {n : ℕ} (B : Bundle n) (V : Row n) : Sheet := ⟨Copy.group B,Mist.shares B V⟩

theorem group_sum {n : ℕ} (B : Bundle n) (V : Row n) (f : Price) :
    (group B V).total f =
    ∑ i, ∑ j : Fin (B.num i), f (Row.pre B.num i.val+j.val) (B.task i) (decide (j.val=0))
      (Mist.piece (B.task i).d (V i) j.val) := by
  change (∑ i : Σ k,Fin (B.num k),f (B.numbers.code i) (B.task i.1)
    (decide (i.2.val=0)) (Mist.shares B V i)) = _
  rw [Fintype.sum_sigma]
  rfl

theorem drop (d : Easy R n) (v : Easy R m) {j : D → ℕ} (l : Easy R j) :
    Easy R (fun x => Mist.piece (n x) (m x) (j x)) := by
  let y := v.sub (d.mul l)
  exact ((d.le y).ite d y).congr fun _ => (min_def _ _).symm

theorem put {B : ∀ x, Bundle (n x)} {W : ∀ x, Row (n x)} (b : Easy R n)
    (m : Values R (fun x => (B x).num)) (w : Values R W)
    (j : ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃q : T → D⦄, View R V q →
      ∀ i : ∀ x, Fin (n (q x)), Easy V (fun x => (i x).val) →
        Fields V (fun x => (B (q x)).task (i x))) :
    Roll R (fun x => group (B x) (W x)) := by
  intro T V q a f r
  simp only [group_sum]
  apply (a b).collect
  intro Y H u k i h
  have e := a.thenView k
  have z := j e i h
  have c := m.pre b e h
  have y := w e i h
  apply (m e i h).collect
  intro Y' H' u' k' i' h'
  exact r (k.thenView k') ((k' c).add h') (z.pull k')
    (h'.zero.congr fun _ => decide_eq_true_iff.symm) (drop (k' z.d) (k' y) h')

theorem Values_mono {W : ∀ x,Row (n x)} (a : Values R W) (v : View R S p) :
    Values S (fun x => W (p x)) :=
  fun {_ _ _} u i g => a (v.thenView u) i g

theorem fill {s : Spec} {c z : Bool} {W V : ∀ x,Row (n x)} {t : D → ℕ}
    (b : Easy R n) (w : Values R W) (v : Values R V) (k : Easy R t) :
    Roll R (fun x => group (Plain.set s c z (W x) (t x)) (V x)) := by
  apply put b _ v
  · intro T H q a i h
    have m := ((Poly.test H (z=true)).and
      (((a b).sub (num _ 3)).le h)).ite (h.add (num _ 4)) h.succ
    exact ⟨a k,m,(a k).add (num _ _),h.succ,num _ _⟩
  intro T H q a i h
  exact (w a i h).mul (num _ _)

end
end Twin.Relay

