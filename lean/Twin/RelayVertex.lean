import Twin.RelayBundleIO

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {U : Line J}
    {p : I ≃ J} {s : Spec} {C Z : ℕ} {f : J → ℝ}
open Line

def vector (d : Number I) (y : I → ℕ) := List.ofFn (fun i => y (d.bij.symm i))

theorem certify (d : Number I) (y : I → ℕ)
    (a : L.opt s (L.LP C) Z (fun i => (y i:ℝ)))
    (u : L.opt s (L.forcedLP C) Z (fun i => (y i:ℝ))) :
    certified s (Poly.sheet d L C Z) (vector d y) := by
  have g := listed d L C Z
  let h := fun i : Fin (Poly.sheet d L C Z).n => (cell (vector d y) i.val:ℝ)
  have e : h ∘ order d L C Z = fun i => (y i:ℝ) := by
    funext i
    change (cell (List.ofFn (fun j => y (d.bij.symm j))) (d.bij i).val:ℝ)=_
    rw [cell_of,Equiv.symm_apply_apply]
  rw [← e] at a u
  exact ⟨(List.length_ofFn).trans (numbered_len d L C Z),
    move_opt g (Q:=(Poly.sheet d L C Z).line.LP C) (fun _ => lp_eq g) a,
    move_opt g (Q:=(Poly.sheet d L C Z).line.forcedLP C) (fun _ => forced_eq g) u⟩

variable {v : ℕ}

theorem sheets (s : Spec) (g : Source v) :
    synced s (pathFile s g) (cacheFile s g) ∧ certified s (pathFile s g) (loadFile s g) :=
  let u := Mist.proved g s
  ⟨words _ (circuit s (CNF.build g)).valid _ _,
    certify _ (Mist.amounts s (CNF.build g)) u.1 u.2.1⟩

end
end Twin.Relay

