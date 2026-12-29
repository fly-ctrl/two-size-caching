import Twin.CollarDecode

namespace Twin.Collar
open Finset Direct

open Direct.Layout
variable {n : ℕ} (G : Graph n) (s : Spec) (k C t : ℕ)

abbrev line := wrap s (trace G k).line
theorem ordered : (line G s k).Word s := word (trace G k).page s

def goal (n : ℕ) := (n*(k+1)+t)*s.ca
def cost := (line G s k).budget s (goal s k t n)

theorem inhabited (a : 0<n) : Nonempty (Obj (Id G k)) :=
  ⟨.inl (.inl (⟨0,a⟩,Clock.head k))⟩

theorem graph (a : 0<n) (w : C/s.a=k+2) (g : s.b≤C) (h : C*s.cb<t) :
    (ordered G s k).input.Static s true C (cost G s k t) ↔ G.Independent t := by
  unfold cost
  rw [iff_valid (ordered G s k) (inhabited G k a)]
  constructor
  · rintro ⟨p,d,f,e⟩
    exact decode f w h e
  intro b
  obtain ⟨p,d,u,r⟩ := (selection G k t).mpr b
  refine ⟨_,_,apply_check (trace G k).page w g u,?_⟩
  rw [line,income]
  exact Nat.mul_le_mul_right s.ca r

theorem bill : cost G s k t =
    2*((n*(k+2)+2*G.edges.card)*s.ca+(n*(k+2)+2*G.edges.card)*s.cb) - goal s k t n := by
  change 2*(wrap s (trace G k).line).allFees s - goal s k t n = _
  rw [all,cards]

theorem count :
    (ordered G s k).input.len = 4*(n*(k+2)+2*G.edges.card) := by
  change Fintype.card (Obj (Id G k)) * 2 = _
  rw [dimensions,cards]
  omega

end Twin.Collar
