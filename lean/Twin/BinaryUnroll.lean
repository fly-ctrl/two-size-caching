import Twin.BinaryRead

namespace Twin.Binary
open Finset Poly
section

theorem chunk_scan {x h : Data} {k : ℕ} {v : List ℕ}
    (w : k+1≤x.length) (a : scan h (x.drop (k+1))=some v) :
    scan (block k h) x=some (chunk (k+1) x::v) := by
  induction k generalizing x with
  | zero =>
    cases x with
    | nil => simp at w
    | cons b x =>
      change scan h x=some v at a
      rw [block_zero,scan,a,chunk_step]
      simp [chunk]
  | succ k u =>
    cases x with
    | nil => simp at w
    | cons b x =>
      rw [List.length_cons] at w
      rw [block_succ,scan,u (x:=x) (by omega) a,chunk_step]
      rfl

theorem scan_ok (l : List ℕ) (x : Data) (h : (pack l).length=x.length) :
    scan (pack l) x=some (numbers l x) := by
  induction l generalizing x with
  | nil =>
    cases x with
    | nil => simp [numbers,pack,scan]
    | cons => simp [pack] at h
  | cons n l w =>
    rw [blocks,pack]
    rw [pack,block,List.length_append,List.length_replicate,List.length_cons] at h
    exact chunk_scan (by omega) (w _ (by rw [List.length_drop];omega))

theorem decode_iff (x : Data) (v : List ℕ) :
    fastParse x=some v ↔ shape x ∧ parse x=v := by
  have l : (left x).length=x.length/2 := by
    simp only [left,List.length_take]
    exact min_eq_left (Nat.div_le_self _ _)
  have r : (right x).length=x.length-x.length/2 := List.length_drop
  constructor
  · intro a
    obtain ⟨b,t,q,_⟩ := origin a
    have u := scan_ok t (right x) (q ▸ b)
    rw [←q] at u
    refine ⟨⟨by omega,by rw [q,unpack_pack]⟩,?_⟩
    rw [parse,q,unpack_pack]
    exact Option.some.inj (u.symm.trans a)
  rintro ⟨⟨h,q⟩,rfl⟩
  have u := scan_ok (unpack (left x)) (right x) (by rw [q];omega)
  rw [q] at u
  exact u

end
end Twin.Binary
