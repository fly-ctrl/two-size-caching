import Twin.RaysOpen
import Twin.SeamReject

namespace Twin.Rays
open Finset Capsule Row

variable {s : Spec} {v : ℕ} {F : Formula v} {D : ℕ}
open Seam

theorem charged (p : chosen s F) (h : (unitNet s F).Fits p (capacity s v)) :
    ∃ D,Charge s (unitNet s F) p (capacity s v) 0 (body s F).duration D := by
  have q := readable s F
  have l : ∀ t,0≤t → t<(body s F).duration → (unitNet s F).level p t≤capacity s v :=
    fun t _ _ => (q.atLast p t).symm.trans_le (h t _)
  obtain ⟨d,r⟩ := bill q l
  refine ⟨d,l,?_,r⟩
  intro t i j r
  exact (q.account p t r i).symm.trans_le (Nat.add_le_add_right (h _ _) _)

theorem near (co : Nat.Coprime s.a s.b) (p : chosen s (repeatAll s F))
    (h : (unitNet s (repeatAll s F)).Fits p (capacity s v))
    (x : (unitNet s (repeatAll s F)).starts p 0 1 < 2*s.L)
    (g : target s (repeatAll s F) < (unitNet s (repeatAll s F)).gain s p + gap s) :
    ∃ x,F.sat x ∧ off x := by
  obtain ⟨d,t⟩ := charged p h
  have w : d<limit s := by
    have e := t.price
    rw [Nat.sub_zero,term,mul_comm _ s.scale] at e
    have l := Nat.mul_lt_mul_of_pos_left g s.scale_pos
    rw [mul_add,← gap_eq co] at l
    omega
  obtain ⟨W,U,e,f,a,k,b,j⟩ := extract t w
  exact decode co k (j.symm.trans_lt x) b (a.trans_lt w)

theorem bound (p : chosen s F) (h : (body s F).path.Fits p (capacity s v)) :
    (body s F).path.value s p ≤ target s F := by
  have l := (readable s F).bound p (Capsule.Board.fits (readable s F) h)
  rw [term,mul_comm _ s.scale] at l
  exact Nat.le_of_mul_le_mul_left l s.scale_pos

theorem read_path (co : Nat.Coprime s.a s.b) (p : chosen s (repeatAll s F))
    (h : (body s (repeatAll s F)).path.Fits p (capacity s v))
    (x : front (body s (repeatAll s F)).path (Seam.split s (repeatAll s F))
         ((body s (repeatAll s F)).path.units p) < ((2*s.L:ℕ):ℝ))
    (g : target s (repeatAll s F) < (body s (repeatAll s F)).path.value s p + gap s) :
    ∃ x,F.sat x ∧ off x := by
  rw [input_level] at x
  exact near co p (Capsule.Board.fits (readable _ _) h) (Nat.cast_lt.mp x) g

end Twin.Rays
