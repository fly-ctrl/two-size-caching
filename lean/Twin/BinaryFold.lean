import Twin.BinaryExecute

namespace Twin.Binary
open Finset Poly
section

def combine : Bool → Bool → Option (List ℕ) → Option (List ℕ)
  | true,b,some v => some (b.toNat::v)
  | false,b,some (n::v) => some ((b.toNat+2*n)::v)
  | _,_,_ => none

def loop : Data → Data → Option (List ℕ) → Option (List ℕ)
  | [],[],z => z
  | c::h,b::x,z => loop h x (combine c b z)
  | _,_,_ => none

def tailRead (x : Data) := loop (left x).reverse (right x).reverse (some [])

theorem step (h x : Data) (c b : Bool) :
    scan (c::h) (b::x)=combine c b (scan h x) := by
  cases c <;> rw [scan] <;> cases scan h x with
  | none => rfl
  | some v => cases v <;> rfl

theorem merged (h x : Data) (z : Option (List ℕ)) (b c : Bool)
    (e : h.length=x.length) :
    loop (h++[c]) (x++[b]) z=combine c b (loop h x z) := by
  induction h generalizing x z with
  | nil => cases x with
    | nil => rfl
    | cons => simp at e
  | cons d h w =>
    cases x with
    | nil => simp at e
    | cons a x =>
      rw [List.cons_append,List.cons_append,loop,loop]
      exact w x _ (Nat.succ.inj e)

theorem matches_scan (h x : Data) (e : h.length=x.length) :
    loop h.reverse x.reverse (some [])=scan h x := by
  induction h generalizing x with
  | nil => cases x with
    | nil => rfl
    | cons => simp at e
  | cons c h w =>
    cases x with
    | nil => simp at e
    | cons b x =>
      have q := Nat.succ.inj e
      rw [List.reverse_cons,List.reverse_cons,step,merged _ _ _ _ _ (by simpa using q),w _ q]

theorem bad_length (h x : Data) (z : Option (List ℕ)) (e : h.length≠x.length) :
    loop h x z=none := by
  induction h generalizing x z with
  | nil => cases x with
    | nil => exact (e rfl).elim
    | cons => rfl
  | cons c h w =>
    cases x with
    | nil => rfl
    | cons b x => exact w x (combine c b z) (fun q => e (congrArg Nat.succ q))

theorem tail_correct (x : Data) : tailRead x = fastParse x := by
  by_cases e : (left x).length=(right x).length
  · exact matches_scan _ _ e
  rw [tailRead,bad_length _ _ _ (by simpa using e),fastParse]
  cases h : scan (left x) (right x) with
  | none => rfl
  | some _ => exact (e (origin h).1).elim

theorem tail_iff (x : Data) (v : List ℕ) :
    tailRead x=some v ↔ shape x ∧ parse x=v := by rw [tail_correct,decode_iff]

theorem tail_exact (v : List ℕ) : tailRead (fastWrite v)=some v := by
  rw [tail_correct,readback]

end
end Twin.Binary
