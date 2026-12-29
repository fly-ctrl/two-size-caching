import Twin.PolyPrinter

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

abbrev Data := List Bool

def flag (u : Data) (i : ℕ) := u.getD i false = true
instance (u : Data) (i : ℕ) : Decidable (flag u i) := inferInstanceAs (Decidable (_=true))

theorem flag_tail (u : Data) (k : ℕ) (b : Bool) :
    flag (b::u) (k+1) ↔ flag u k := by simp [flag,List.getD_eq_getElem?_getD]
theorem flag_zero (u : Data) (b : Bool) : flag (b::u) 0 ↔ b=true := Iff.rfl

structure Bits (R : D → Env) (a : D → Data) : Prop where
  len : Easy R (fun x => (a x).length)
  get : ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃p : T → D⦄, View R V p →
    ∀ ⦃i : T → ℕ⦄, Easy V i → Fast V (fun x => flag (a (p x)) (i x))

variable {a b : D → Data}

theorem Bits.pull {p : D' → D} (u : Bits R a) (h : View R S p) :
    Bits S (fun i => a (p i)) :=
  ⟨h u.len,fun {_ _ _} w {_} e => u.get (h.thenView w) e⟩

theorem Bits.equal (u : Bits R a) (v : Bits R b) : Fast R (fun x => a x=b x) := by
  have f : Fast R (fun x => ∀ i : Fin (a x).length,
      flag (a x) i.val ↔ flag (b x) i.val) :=
    u.len.all fun h _ e => (u.get h e).iff (v.get h e)
  apply ((u.len.eq v.len).and f).congr
  intro x
  constructor
  · rintro ⟨h,g⟩
    apply List.ext_getElem h
    intro i he hf
    have q := g ⟨i,he⟩
    simp only [flag,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem he,
      List.getElem?_eq_getElem hf,Option.getD_some] at q
    exact Bool.eq_iff_iff.mpr q
  intro h
  simp [h]

def tape (u : Data) : Env := ⟨fun i => Nat.casesOn i u.length
  (fun j => if flag u j then 1 else 0),fun _ => 0⟩

theorem raw : Bits tape id := by
  refine ⟨(num tape 0).read,?_⟩
  intro T V p h i e
  exact ((e.succ.read).eq (num _ 1)).congr (fun x => by
    rw [h.input]
    change (if flag (p x) (i x) then 1 else 0)=1 ↔ _
    simp)

theorem small (u : Data) : (tape u).small (u.length+1) := by
  intro i
  cases i with
  | zero => exact ⟨Nat.le_succ _,Nat.zero_le _⟩
  | succ i =>
    refine ⟨?_,Nat.zero_le _⟩
    change (if flag u i then 1 else 0) ≤ _
    split <;> omega

end
end Twin.Poly
