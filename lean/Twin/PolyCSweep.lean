import Twin.PolyCErase

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

noncomputable section
variable (c : Cmd) (x y : Data)

def passing (i : ℕ) := (engine c false).frame .sweep (scan c x y i) i
def returning (c : Cmd) (y : Data) (i : ℕ) := (engine c false).frame .rewind (tagged c y) i
def printed (c : Cmd) (y : Data) := (engine c false).frame .win (blank c y) 0

theorem sweep (i : ℕ) (h : i≤boundary x y) :
    Force (machine c false) (passing c x y 0) (passing c x y i) i := by
  induction i with
  | zero => exact Force.refl _ _
  | succ i p =>
    apply (p (by omega)).seq
    have f : ¬eof (scan c x y i i)=true := by rw [scan_here,dirty_end]; omega
    exact (engine c false).single_to (scan c x y i) i 2
      (by intro e; contradiction) (by simp only [engine,edges,f,Bool.false_eq_true,↓reduceIte])
      (scan_tick _ _ _ i) rfl

theorem turn :
    Force (machine c false) (passing c x y (boundary x y))
      (returning c y (boundary x y)) 1 := by
  let i := boundary x y
  have f : eof (scan c x y i i)=true := by rw [scan_here,dirty_end]
  exact (engine c false).single_to (scan c x y i) i 0
    (by intro e; contradiction) (by simp only [engine,edges,f,↓reduceIte])
    ((scan_tick _ _ _ i).trans (scan_end c x y)) rfl

theorem rewind (i : ℕ) :
    Force (machine c false) (returning c y i) (printed c y) (i+1) := by
  induction i with
  | zero =>
    exact (engine c false).single_to (tagged c y) 0 0
      (by intro e; contradiction) (by simp [engine,edges,tagged])
      (clear_home _ _) rfl
  | succ i p =>
    have a : Force (machine c false) (returning c y (i+1)) (returning c y i) 1 :=
      (engine c false).single_to (tagged c y) (i+1) 1
         (by intro e; contradiction) (by simp [engine,edges,tagged]) (no_write _ _) rfl
    exact (a.seq p).mono (by omega)

theorem clean :
    Force (machine c false) (finish false c (emptyGuess x) (result y))
      (printed c y) (boundary x y*2+2) := by
  have h : passing c x y 0=finish false c (emptyGuess x) (result y) := by
    rw [passing,scan_zero]; rfl
  rw [← h]
  exact (((sweep _ _ _ _ le_rfl).seq (turn _ _ _)).seq (rewind _ _ _)).mono (by omega)
end

end Counter

end
end Twin.Poly
