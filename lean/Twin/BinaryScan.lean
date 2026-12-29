import Twin.BinaryQuick

namespace Twin.Binary
open Finset Poly
section

def scan : Data → Data → Option (List ℕ)
  | [],[] => some []
  | true :: u, b :: x => do return b.toNat :: (← scan u x)
  | false :: u, b :: x => do
    let y :: z ← scan u x | none
    return (b.toNat+2*y) :: z
  | _,_ => none

def fastParse (x : Data) := scan (left x) (right x)

theorem origin {u x : Data} {v : List ℕ} (h : scan u x=some v) :
    u.length=x.length ∧ ∃ a, u=pack a ∧ a.length=v.length := by
  induction u generalizing x v with
  | nil =>
    cases x with
    | nil =>
      rw [scan,Option.some.injEq] at h
      exact ⟨rfl,[],rfl,congrArg List.length h⟩
    | cons => cases h
  | cons b u w =>
    cases x with
    | nil => cases b <;> cases h
    | cons y x =>
      cases b <;> rw [scan] at h
      · cases a : scan u x with
        | none => rw [a] at h;cases h
        | some z =>
          obtain ⟨e,l,f,g⟩ := w a
          cases z with
          | nil => rw [a] at h;cases h
          | cons d r =>
            rw [a] at h
            change some ((y.toNat+2*d)::r)=some v at h
            injection h
            subst v
            cases l with
            | nil => simp at g
            | cons n l =>
              refine ⟨congrArg Nat.succ e,(n+1)::l,?_,g⟩
              rw [f,pack,pack,block_succ]
      · cases a : scan u x with
        | none => rw [a] at h;cases h
        | some z =>
          obtain ⟨e,l,f,g⟩ := w a
          rw [a] at h
          change some (y.toNat::z)=some v at h
          injection h
          subst v
          exact ⟨congrArg Nat.succ e,0::l,by rw [f,pack,block_zero],congrArg Nat.succ g⟩

end
end Twin.Binary
