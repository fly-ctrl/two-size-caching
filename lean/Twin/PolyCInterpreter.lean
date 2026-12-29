import Twin.PolyCDivide

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

def field (x : Input) (i : ℕ) :=
  if i=0 then x.data.length else
    if (i-1)%2=0 then (peek x.data ((i-1)/2)).toNat else (x.guess ((i-1)/2)).toNat

def oracle (x : Input) : Env := ⟨field x,fun _ => 0⟩
def plain (x : Input) := tape x.data

def Access (u : Input → Env) :=
  ∀ ⦃f⦄, Impl f → Impl (fun x y => (u x).input (f x y))

theorem access_oracle : Access oracle := by
  intro f a
  have b := a.sub (num 1)
  have c := b.div (num 2)
  exact a.cond input_len ((b.mod (num 2)).cond (c.read false) (c.read true))

theorem access_plain : Access plain := by
  intro f a
  apply (a.cond input_len ((a.sub (num 1)).read false)).congr
  intro x y
  generalize f x y=z
  cases z with
  | zero => rfl
  | succ i =>
    change (if i+1=0 then x.data.length else (peek x.data (i+1-1)).toNat)=
      if flag x.data i then 1 else 0
    simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,peek_eq,flag]
    have p (v : Bool) : v.toNat=if v then 1 else 0 := by cases v <;> rfl
    exact p _

def evaluate (t : Term) (a : Input → Env) (x : Input) (y : Args) :=
  t.val ⟨(a x).input,y⟩

theorem interpret {a : Input → Env} (u : Access a) (t : Term) : Impl (evaluate t a) := by
  induction t with
  | lit n => exact num n
  | var i => exact variable_at i
  | read b ih => exact u ih
  | bin o t b ih ig => exact ih.bin ig o
  | cond c t b h ih ig => exact h.cond ih ig
  | loop n b ih ig => exact ih.sum ig

end Counter

end
end Twin.Poly
