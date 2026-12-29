import Twin.PaceCode

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace RAM

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

variable {enc : D → Data}

theorem model {p : D' → D} (u : View (byte enc) S p)
    {t r a b s z : D' → ℕ} (e : Easy S t) (h : Easy S r) (f : Easy S a)
    (g : Easy S b) (i : Easy S s) (j : Easy S z) :
    Counter.Model (extended enc) S
      (fun x => (p x,⟨t x,r x,a x,b x,s x,z x⟩)) := by
  constructor
  · rintro (_|_|_|_|_|_|_)
    · exact e
    · exact h
    · exact f
    · exact g
    · exact i
    · exact j
    exact num _ 0
  intro T V q v k y
  exact y.read.congr fun x => by rw [v.input,u.input];rfl

theorem access (c : Code) (enc : D → Data) :
    Accessible (byte enc) (fun x => c.device (enc x)) := by
  refine ⟨⟨c.words,fun _ => rfl⟩,⟨c.limit,fun _ => rfl⟩,⟨c.turns,fun _ => rfl⟩,?_,?_,?_⟩
  · intro T V p v t r a b
    have o := num V 0
    exact (model v a b o o o o).eval c.addr
  · intro T V p v t r a b
    have o := num V 0
    exact (model v a b o o o o).eval c.peer
  intro T V p v t r a b s z e h f g i j
  exact ((model v e h f g i j).eval c.guard).zero

theorem uniform {m : D → Device} :
    Accessible (byte enc) m ↔ ∃ p : Code, ∀ x, p.device (enc x)=m x := by
  refine ⟨concrete,?_⟩
  rintro ⟨p,h⟩
  have y : m=(fun x => p.device (enc x)) := (funext h).symm
  rw [y]
  exact access p enc

end RAM

end
end Twin.Pace

