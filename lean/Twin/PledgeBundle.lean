import Twin.PledgePages

namespace Twin.Pledge
open Finset Capsule Row
section

open Poly Relay
variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}

variable {s : Spec} {t : D → ℕ}

variable {B : ∀ x,Bundle (n x)} {W V X : ∀ x,Row (n x)} {z c : Bool}

theorem term {d y l j : D → ℕ} (a : Easy R d) (b : Easy R y)
    (u : Easy R l) (f : Easy R j) :
    Easy R (fun x => meaning (d x) (y x) (l x) (j x)) :=
  let h := f.lt (b.div a)
  ((num _ 2).mul (u.add (h.ite (a.mul f) (num _ 0)))).add h.bit

theorem tables (b : Easy R n) (m : Values R (fun x => (B x).num))
    (w : Values R W) (v : Values R V)
    (j : ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃q : T → D⦄, View R V q →
      ∀ i : ∀ x, Fin (n (q x)), Easy V (fun x => (i x).val) →
        Fields V (fun x => (B (q x)).task (i x))) :
    Roll R (fun x => recorded (B x) (W x) (V x)) := by
  intro T H q a f r
  simp only [lookup]
  apply (a b).collect
  intro Y J u k i h
  have e := a.thenView k
  have z := j e i h
  have o := m.pre b e h
  have y := w e i h
  have l := v.pre b e h
  apply (m e i h).collect
  intro Y' J' u' k' i' h'
  exact r (k.thenView k') ((k' o).add h') (z.pull k')
    (h'.zero.congr fun _ => decide_eq_true_iff.symm) (term (k' z.d) (k' y) (k' l) h')

theorem plain (s : Spec) (c z : Bool) (b : Easy R n) (w : Values R W)
    (v : Values R V) (k : Easy R t) :
    Entries R (fun x => layer s c z (W x) (V x)) t := by
  apply tables (B:=fun x => Plain.set s c z (W x) (t x)) b _ v v
  · intro T H q a i h
    have m := ((Poly.test H (z=true)).and
      (((a b).sub (num _ 3)).le h)).ite (h.add (num _ 4)) h.succ
    exact ⟨a k,m,(a k).add (num _ _),h.succ,num _ _⟩
  intro T H q a i h
  exact (w a i h).mul (num _ _)

end
end Twin.Pledge

