import Twin.Export

namespace Twin.Poly
open Finset
section

/- Fixed expressions using nonnegative integers. Parameters are a stack
   of loop indices. Only read can see the original input. -/
structure Env where
  input : ℕ → ℕ
  arg : ℕ → ℕ := fun _ => 0

def Env.push (e : Env) (y : ℕ) : Env :=
  ⟨e.input,fun i => Nat.casesOn i y e.arg⟩

def Env.small (e : Env) (k : ℕ) := ∀ i, e.input i ≤ k ∧ e.arg i ≤ k

theorem Env.small.push {e : Env} {k y : ℕ} (h : e.small k) (g : y≤k) :
    (e.push y).small k := by
  intro i
  refine ⟨(h i).1,?_⟩
  cases i with
  | zero => exact g
  | succ i => exact (h i).2

theorem Env.small.mono {e : Env} {k y : ℕ} (h : e.small k) (g : k≤y) : e.small y :=
  fun i => ⟨(h i).1.trans g,(h i).2.trans g⟩

inductive Op
  | add | sub | mul | div | mod

def Op.apply (p : Op) (a b : ℕ) : ℕ :=
  match p with
  | .add => a+b
  | .sub => a-b
  | .mul => a*b
  | .div => a/b
  | .mod => a%b

theorem Op.limit (p : Op) (a b : ℕ) : p.apply a b ≤ a+b+a*b := by
  have c := Nat.div_le_self a b
  have d := Nat.mod_le a b
  cases p <;> simp only [apply] <;> omega

inductive Term
  | lit (n : ℕ)
  | var (i : ℕ)
  | read (a : Term)
  | bin (op : Op) (a b : Term)
  | cond (c a b : Term)
  | loop (n body : Term)

namespace Term

def val : Term → Env → ℕ
  | .lit n, _ => n
  | .var i, e => e.arg i
  | .read a, e => e.input (a.val e)
  | .bin p a b, e => p.apply (a.val e) (b.val e)
  | .cond c a b, e => if c.val e=0 then a.val e else b.val e
  | .loop n b, e => ∑ i : Fin (n.val e), b.val (e.push i.val)

/-- Charge one plus the magnitude of every value. Count both branches
    of a test, and each loop body at every index. -/
def cost (t : Term) (e : Env) : ℕ :=
  1 + t.val e + match t with
  | .lit _ | .var _ => 0
  | .read a => a.cost e
  | .bin _ a b => a.cost e + b.cost e
  | .cond c a b => c.cost e + a.cost e + b.cost e
  | .loop n b => n.cost e + ∑ i : Fin (n.val e), b.cost (e.push i.val)

theorem le_cost (t : Term) (e : Env) : t.val e ≤ t.cost e := by
  cases t <;> rw [cost] <;> omega

end Term

end
end Twin.Poly
