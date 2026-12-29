import Twin.SeamFirm

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Twin.Mist
variable {s : Spec} {v : ℕ} {V U : Panel v} {F : Formula v}
def following (s : Spec) (F : Formula v) :
    Ink (suffix s F) (capacity s v) (middle s v) (stop s v) .frozen :=
  through s false (through s true (Mist.terminal s v) F.pos) F.neg

theorem positive (a : begins F) : 0<v := by
  obtain ⟨e,_,_⟩ := a
  exact lt_of_le_of_lt (Nat.zero_le _) (e 0).isLt

def startAmounts (s : Spec) (F : Formula v) (t) :
    ((body s F).out t).N.Id → ℕ :=
  Sum.elim (shares (Plain.set s false false (raised v) t) (hybrid s v))
    ((following s F).fill (t+(openSlab s v).duration))

def vector (s : Spec) (F : Formula v) :
    Vector ((body s F).out 0).N := Mist.units (startAmounts s F 0)

theorem tiles (s : Spec) (a : begins F) (t) :
    Tile ((body s F).out t) (Mist.units (startAmounts s F t)) (capacity s v)
      t (t+(body s F).duration) (2*v) (hybrid s v) (stop s v) .frozen := by
  let A := openSlab s v
  let B := suffix s F
  have m := positive a
  have p := ((allowed s v m).either false).done t
  have q := (following s F).done (t+A.duration)
  have u := attach p q (A.good t) (B.good _) (A.moves t) (B.moves _)
        (by omega) (special s v t) (upper_middle s v m) (first_two s v)
  rw [← units_join] at u
  simp only [body,Block.seq,← add_assoc]
  exact u

theorem optimal (s : Spec) (a : begins F) :
    let L := (body s F).path
    let K := capacity s v
    let Z := target s F
    L.opt s (L.LP K) Z (vector s F) ∧ L.opt s (L.forcedLP K) Z (vector s F) :=
  optimum ((body s F).good 0) (by rw [zero_add,term,Nat.mul_comm]) (tiles s a 0)

theorem one_level (s : Spec) (a : begins F) :
    incoming ((body s F).out 0).N (vector s F) 0 1 = ((s.L+s.a:ℕ):ℝ) := by
  have e := (tiles s a 0).line.2.1 1 (by have := positive a;omega)
  rw [first_two s v 1 (by decide)] at e
  obtain ⟨g,_,_,d⟩ := a
  have r := left_col (middle s v) (g 0)
  rw [first_side,d] at r
  simp only [mul_zero,zero_add,pre_zero] at r
  rw [r] at e
  exact e

end
end Twin.Seam
