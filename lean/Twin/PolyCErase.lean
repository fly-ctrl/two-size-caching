import Twin.PolyCNP

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

noncomputable section
variable (c : Cmd) (x y : Data)
def dirty := reel c (emptyGuess x) (result y)
def tagged (c : Cmd) (y : Data) (i : ℕ) := {blank c y i with home:=decide (i=0)}
def scan (i j : ℕ) :=
  if j<i then tagged c y j else dirty c x y j
def boundary (x y : Data) := max x.length y.length

theorem dirty_home (i : ℕ) : shell (dirty c x y i)=tagged c y i := rfl
theorem dirty_end (i : ℕ) : eof (dirty c x y i)=true ↔ boundary x y≤i := by
  simp [eof,dirty,reel,cells,result,boundary,emptyGuess]

theorem dirty_blank (i : ℕ) (e : boundary x y<i) : dirty c x y i=tagged c y i := by
  obtain ⟨b,d⟩ := max_lt_iff.mp e
  simp [dirty,reel,tagged,cells,result,emptyGuess,List.getElem?_eq_none b.le,
    List.getElem?_eq_none d.le,blank,bare,show (0:ℕ)≠i by omega,show i≠0 by omega]

theorem scan_here (i : ℕ) : scan c x y i i=dirty c x y i := if_neg (Nat.lt_irrefl i)
theorem scan_tick (i : ℕ) :
    Function.update (scan c x y i) i (shell (scan c x y i i))=scan c x y (i+1) := by
  funext j
  by_cases e : j=i
  · subst j
    rw [Function.update_self,scan_here,dirty_home]
    exact (if_pos (Nat.lt_succ_self i)).symm
  rw [Function.update_of_ne e]
  unfold scan
  split_ifs <;> first | rfl | omega

theorem scan_zero : scan c x y 0=dirty c x y := by funext i; simp [scan]
theorem scan_end : scan c x y (boundary x y+1)=tagged c y := by
  funext i
  unfold scan
  split
  · rfl
  exact dirty_blank _ _ _ _ (by omega)

theorem clear_home :
    Function.update (tagged c y) 0 (bare _ (tagged c y 0).orig)=blank c y := by
  funext i
  cases i with
  | zero =>
    rw [Function.update_self]
    rfl
  | succ i =>
    rw [Function.update_of_ne (Nat.succ_ne_zero _)]
    simp [tagged,blank,bare]
end

end Counter

end
end Twin.Poly
