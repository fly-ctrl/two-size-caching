import Twin.RaysAttained

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

open Axis
variable {r : Bool} {v : ℕ}

open Capsule.CNF Make
variable (G : Source v) (A : Start.Setup s (2*CNF.mass G))

variable {I : Type} [Fintype I]

def range (L : Line I) (s : Spec) (r : Bool) (u v e k : ℕ) (p : I → Bool) :=
  Axis.complete s u v≤Axis.volume L p+e ∧
    Axis.high r u v≤number L (Axis.high r s.a s.b) p+k

theorem cover {L : Line I} {u v a b} (w : witness L s r C u v a b) (x : a≤e) (y : b≤k) :
    ∃ p z,Physical L p C z ∧ range L s r u v e k p := by
  obtain ⟨p,z,j,c,d⟩ := w
  exact ⟨p,z,j,by omega,by omega⟩

theorem yes (co : Nat.Coprime s.a s.b) (d : pays s r)
    (h : frontier s r e k ∨ ∃ x,sat G x) :
    ∃ p z,Physical (Make.path G A) p (cap G s) z ∧
      range (Make.path G A) s r (U G s) (V G s) e k p := by
  obtain ⟨a,b,f,w⟩ := witnesses (region G A co) d
  rcases h with h|h
  · cases r
    · rcases (show s.a≤e ∨ s.a≤k from h) with g|g
      · exact cover a g (Nat.zero_le _)
      exact cover f (Nat.zero_le _) g
    rw [frontier,if_pos rfl] at h
    rcases h with g|⟨g,t⟩|g|⟨_,g,t⟩
    · exact cover b g (Nat.zero_le _)
    · exact cover a g t
    · exact cover f (Nat.zero_le _) g
    exact cover (extra G A co d) g t
  exact cover (w h) (Nat.zero_le _) (Nat.zero_le _)

theorem no (co : Nat.Coprime s.a s.b) (d : pays s r) {p}
    (f : (Make.path G A).Fits p (cap G s))
    (h : range (Make.path G A) s r (U G s) (V G s) e k p) :
    frontier s r e k ∨ ∃ x,sat G x := by
  apply (certain G A co d p f).imp_left
  intro u
  unfold E K frontier at u
  unfold range at h
  unfold frontier
  have := s.hab
  split <;> split at u <;> omega

end Border

end

end Twin.Rays
