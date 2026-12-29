import Twin.RaysPosition

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Start.Setup
variable {s : Spec} {v : ℕ} (G : Setup s v)

def skip (c : Bool) : Ix s v :=
  if c then .inl ⟨G.i,G.ib⟩ else .inr ⟨G.j,G.last⟩

def take (c) (i) := decide (G.skip c≠i)

def busy (c : Bool) : Ix s v → ℕ :=
  Sum.elim (fun i => if i.val<G.i then s.a*i.val
      else 2*s.L+s.a*(i.val-G.i-(if c then 1 else 0)))
    (fun j => if j.val<G.j then (2*s.L-s.b*G.j)+s.b*j.val else 2*s.L+s.b*j.val)

def spare (s : Spec) (v : ℕ) := 2*s.L+s.b*base s v
def place (c : Bool) (i) := if i=G.skip c then spare s v else G.busy c i

variable {c : Bool}

theorem safe {i : Fin (2*s.m)} (e : G.i≤i.val) (x : Sum.inl i≠G.skip c) :
    G.i+(if c then 1 else 0)≤i.val := by
  cases c
  · simpa
  have : i.val≠G.i := fun z => x (congrArg Sum.inl (Fin.ext z))
  simp only [↓reduceIte];omega

theorem safeB {j : Fin (big s v)} (e : G.j≤j.val) (y : Sum.inr j≠G.skip c) :
    G.j+(if c then 0 else 1)≤j.val := by
  cases c
  · have : j.val≠G.j := fun z => y (congrArg Sum.inr (Fin.ext z))
    simp only [Bool.false_eq_true,↓reduceIte];omega
  simpa

theorem first_end {i : Fin (2*s.m)} (h : i.val<G.i) :
    G.busy c (.inl i)+s.a≤2*s.L-s.b*G.j := by
  simp only [busy,Sum.elim_inl,if_pos h]
  have := next (d:=s.a) h
  have := G.tier.cost
  omega

theorem earlier_end {j : Fin (big s v)} (h : j.val<G.j) :
    G.busy c (.inr j)+s.b≤2*s.L := by
  simp only [busy,Sum.elim_inr,if_pos h]
  have := next (d:=s.b) h
  have := G.tier.cost
  omega

theorem last_end {i : Fin (2*s.m)} (h : G.i≤i.val) (x : Sum.inl i≠G.skip c) :
    G.busy c (.inl i)+s.a≤2*s.L+s.b*(G.j+(if c then 0 else 1)) := by
  simp only [busy,Sum.elim_inl,if_neg h.not_gt]
  have u := G.safe h x
  have k := next (d:=s.a) i.isLt
  rw [sizeA] at k
  have l := G.tier.sum
  have f : Gap.gapUnit s≤s.a := Nat.le_of_dvd s.ha (Nat.gcd_dvd_left ..)
  have := s.hab
  rw [mul_tsub,mul_tsub, mul_add]
  have w := Nat.mul_le_mul_left s.a u
  rw [mul_add] at w
  cases c <;> simp only [Bool.false_eq_true,↓reduceIte,mul_one,mul_zero] at * <;> omega

theorem free_spare {i : Ix s v} (x : i≠G.skip c)
    (h : Sum.elim (fun _ => True) (fun j => j.val<base s v) i) :
    G.busy c i+G.path.size i≤spare s v := by
  have w := G.mid
  rcases i with i|j
  · by_cases d : i.val<G.i
    · have k := G.first_end (c:=c) d
      change G.busy c (.inl i)+s.a≤2*s.L+_
      exact k.trans (by omega)
    exact (G.last_end (le_of_not_gt d) x).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by split <;> omega)) _)
  by_cases d : j.val<G.j
  · exact (G.earlier_end (c:=c) d).trans (Nat.le_add_right _ _)
  change j.val<base s v at h
  change G.busy c (.inr j)+s.b ≤ _
  simp only [spare,busy,Sum.elim_inr,if_neg d]
  have := next (d:=s.b) h
  omega

end Start.Setup

end

end Twin.Rays
