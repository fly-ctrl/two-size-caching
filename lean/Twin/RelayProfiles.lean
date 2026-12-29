import Twin.RelayMix

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {D E H : Type} {R : D → Env} {S : E → Env} {U : H → Env}
    {p : E → D} {n m : D → ℕ}


variable {s : Spec} {σ z : Bool} {t : D → ℕ}

theorem columns (a : Easy R n) : Easy R (fun x => Cols (n x)) :=
  ((num _ 2).mul a).add (num _ 3)

theorem steady (s : Spec) (a : Easy R n) : Values R (fun x => Mist.middle s (n x)) := by
  intro T V q b i e
  have u := b ((num _ 2).mul a)
  exact (e.lt u).ite (((e.mod (num _ 2)).zero).ite (num _ _) (num _ _))
    ((e.eq u).ite (num _ _) (num _ _))

theorem band (a : Easy R n) (z : Bool) (j : Fin 3) :
    Values R (fun x => weight (v:=n x) (fun _ => z) j) := by
  intro T V q b i e
  have h := b a
  have f := ((e.div (num _ 2)).lt h)
  have y := ((e.mod (num _ 2)).zero.iff (Poly.test _ (z=true))).congr
    (Q:=fun x => z=decide ((i x).val%2=0)) fun x => by cases z <;> simp
  apply (f.ite (y.ite (num _ 2) (num _ 1))
    ((e.eq (((num _ 2).mul h).add (num _ j.val))).ite (num _ 2) (num _ 1))).congr
  intro x
  unfold weight
  by_cases u : (i x).val/2<n (q x) <;> simp [u]

theorem occupied (s : Spec) (a : Easy R n) (z : Bool) (j : Fin 3) :
    Values R (fun x => Capsule.grid s (v:=n x) (fun _ => z) j) :=
  fun {_ _ _} h i e => (band a z j h i e).mul (num _ s.L)

theorem reserves (s : Spec) (j : Fin 3) (a : Easy R n) :
    Values R (fun x => Mist.middle s (n x)-Mist.Blend.cut s (tag (n x) j)) := by
  intro T V q b i e
  have h : Fast V (fun x => i x=tag (n (q x)) j) :=
    (e.eq (((num _ 2).mul (b a)).add (num _ j.val))).congr fun _ => by rw [Fin.ext_iff];rfl
  exact (steady s a b i e).sub (h.ite (num _ s.a) (num _ 0))

theorem marks (a : Easy R n) {e : ∀ x,Triple (n x)}
    (b : ∀ j,Easy R (fun x => (e x j).val)) (j : Fin 3) (σ : Bool) :
    Marked R (n:=fun x => Cols (n x)) (fun x => {side (e x j) σ,tag (n x) j}) := by
  intro T V q c i h
  have f := (((num _ 2).mul (b j)).add (num _ (if σ then 1 else 0)))
  have y := ((num _ 2).mul a).add (num _ j.val)
  exact ((h.eq (c f)).or (h.eq (c y))).congr fun _ => by
    simp [Fin.ext_iff,side,tag]

end
end Twin.Relay
