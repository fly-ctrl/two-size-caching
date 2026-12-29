import Twin.RelayOrder

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {U : Line J}
    {p : I ≃ J} {s : Spec} {C Z : ℕ} {f : J → ℝ}
open Line

theorem bijective (a : Match L U p) (w : L.Word s) (d : Number I)
    (h : (Wire.encode w.input d).Ok) :
    (a.word w).input.Same ((Wire.encode w.input d).input h)
      (p.symm.trans (d.bij.trans (finCongr (Wire.length_sizes w.input d)))) := by
  have u := (letters a w).symm
  have b := Wire.same w.input d h
  refine ⟨u.length.trans b.length,fun j => (b.sizes _).trans (u.sizes j),?_⟩
  intro t k e
  exact (b.atSlot (t.cast u.length) k e).trans
    (congrArg _ (u.atSlot t (t.cast u.length) rfl))

def synced (s : Spec) (P W : File) :=
  P.W.sizes=W.W.sizes ∧ W.C=P.C ∧ W.Z=P.line.budget s P.Z ∧
  P.W.trace.length=P.n*2 ∧ ∃ (h : P.n=W.n) (u : P.line.Word s) (v : W.W.Ok),
    u.input.Same (W.W.input v) (finCongr h)

theorem words (d : Number I) (w : L.Word s) (C Z : ℕ) :
    synced s (Poly.sheet d L C Z)
      ⟨Wire.encode w.input d,C,L.budget s Z⟩ := by
  have a := listed d L C Z
  refine ⟨rfl,rfl,(same_budget a s Z).symm,?_,rfl,a.word w,Wire.encode_ok _ _,?_⟩
  · simp [Poly.sheet,File.n,catalog,Nat.mul_two]
  have y : (order d L C Z).symm.trans (d.bij.trans (finCongr (Wire.length_sizes w.input d))) =
      finCongr (show (Poly.sheet d L C Z).n=(Wire.encode w.input d).sizes.length from rfl) := by
    ext i
    obtain ⟨j,rfl⟩ := (order d L C Z).surjective i
    exact congrArg (fun z => (d.bij z).val) ((order d L C Z).symm_apply_apply j)
  rw [← y]
  exact bijective a w d _

def certified (s : Spec) (P : File) (Y : List ℕ) :=
  let y := fun i : Fin P.n => (cell Y i.val:ℝ)
  Y.length=P.n ∧ P.line.opt s (P.line.LP P.C) P.Z y ∧
    P.line.opt s (P.line.forcedLP P.C) P.Z y

end
end Twin.Relay
