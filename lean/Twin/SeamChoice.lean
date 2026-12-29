import Twin.SeamDock

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Line
variable {I J : Type} [Fintype I] [Fintype J]
    {s : Spec} {L : Line I} {M : Line J} {n m C : ℕ}

def signedOff {v} (F : Formula v) := ∃ x,F.sat x ∧ off x
def wire (L : Line I) (n : ℕ) (s : Spec) {v} (F : Formula v) :=
  merge L (body s F).path n (Seam.split s F)
def optimum (L : Line I) (s : Spec) (p : I → Bool) {v} (F : Formula v) :=
  L.value s p+target s F

def plan (L : Line I) (s : Spec) (C Z k : ℕ) :=
  ∃ p a, Physical L p C a ∧ L.value s p + k=Z

namespace Dock
variable {v : ℕ} {F : Formula v} {p q : I → Bool}
variable (h : Dock s L (capacity s v) n p q)
include h

theorem fractional (a : begins F) :
    let M := wire L n s F
    let Z := optimum L s p F
    let C := capacity s v
    let x := Sum.elim (L.units p) (vector s F)
    M.opt s (M.LP C) Z x ∧ M.opt s (M.forcedLP C) Z x := by
  obtain ⟨b,u,r⟩ := h.red
  have t : s.L+s.a≤capacity s v := by rw [cap_add];have := s.a_le;omega
  exact (h.joint F).joined (u.lastLP h.word h.opens t r) (frontLP s a)
    (whole h.word (fit h.word u) h.best) (optimal s a).1

theorem stick {x : Bits v} {r : I → Bool} {d k : ℕ} (e : F.sat x)
    (a : pre (table s x) 1≤d) (b : Low L r (capacity s v) n d)
    (g : L.value s r+k=L.value s p) :
    plan (wire L n s F) s (capacity s v) (optimum L s p F) k := by
  obtain ⟨u,m,y⟩ := b
  obtain ⟨z,v,w,t⟩ := housed s e
  have right := from_house ((body s F).good 0) w.toStored
  have j := (h.joint F).physical m right d y (fun i f => (small_home w i f).trans a)
  refine ⟨_,_,j,?_⟩
  rw [wire,value_add,optimum]
  change L.value s r+(body s F).path.value s z + _=_
  omega

theorem yes (a : begins F) (r : signedOff F) :
    plan (wire L n s F) s (capacity s v) (optimum L s p F) 0 := by
  obtain ⟨x,m,e⟩ := r
  exact h.stick m (((first_limit s x a).2 e).le.trans (Nat.le_add_right _ _)) h.red rfl

theorem fallback (a : begins F) (r : ∃ x,F.sat x) :
    plan (wire L n s F) s (capacity s v) (optimum L s p F) (Gap.least s) := by
  obtain ⟨x,m⟩ := r
  exact h.stick m (first_limit s x a).1 h.blue h.cost
end Dock

end
end Twin.Seam

