import Twin.PaceSpace

namespace Twin.Pace
open Finset Poly
noncomputable section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}
open Chain
variable {k v r : D → ℕ} {C : ∀ x, Chain (k x) (v x)}

def byte (enc : D → Data) (x : D) := tape (enc x)

theorem emits {enc f : D → Data} (b : Bits (byte enc) f) :
    ∃ P : Program, ∀ x, P.emit (enc x)=f x := by
  obtain ⟨n,h⟩ := b.len
  obtain ⟨u,g⟩ := b.get (down (byte enc) (fun x => n.val (tape (enc x))))
    (index (byte enc) (fun x => n.val (tape (enc x))))
  refine ⟨⟨n,u⟩,fun x => ?_⟩
  unfold byte at h
  apply List.ext_getElem
  · simp only [Program.emit,List.length_ofFn,h]
  intro i hi y
  simp only [Program.emit,List.getElem_ofFn]
  have l : i<n.val (tape (enc x)) := by rw [h]; exact y
  have v := g ⟨x,⟨i,l⟩⟩
  change u.val ((tape (enc x)).push i)=0 ↔ flag (f x) i at v
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,v,flag,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem y,Option.getD_some]

def Translates (enc : D → Data) (A : D → Prop) (s : Spec) (w : Want) (cap : D → ℕ) :=
  ∃ (P : Program) (c : Counter.Cmd) (d : ℕ), ∀ x,
    let y := P.emit (enc x)
    Prints c d (enc x) y ∧ (A x ↔ w.language s y) ∧
    (decode y).code=y ∧ (decode y).C=cap x

theorem Source.reduce {enc : D → Data} (s : Spec) (w : Want) (c : Source (byte enc) C)
    (u : Easy (byte enc) r) (ha : ∀ x, 0<k x) (hr : ∀ x, 0<r x) :
    Translates enc (fun x => (C x).Clique (r x)) s w
      (fun x => 4*k x*s.L+extra s w) := by
  obtain ⟨P,g⟩ := emits ((c.periods s u).writer s ((num _ 4).mul c.count) u w).code
  obtain ⟨z,d,v⟩ := program P
  refine ⟨P,z,d,fun x => ⟨v _,?_,?_,?_⟩⟩
  · rw [g]
    exact ((C x).reduction s (ha x) (hr x)).trans
      (equivalence s _ (positive s (r x) (ha x)) (by have := ha x;omega) (hr x) w)
  · rw [g,decode_code]
  rw [g,decode_code,capacity]

end
end Twin.Pace

