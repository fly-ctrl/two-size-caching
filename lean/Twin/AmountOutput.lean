import Twin.AmountIndex

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {q : J → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {k : Kit s} {G : Capsule.CNF.Source v}

namespace Output
variable (k : Kit s) (G : Capsule.CNF.Source v)

def overhead := Kit.quadratic s k.T*(Capsule.CNF.mass G+k.n)^2
def ceiling := overhead k G*max s.ca s.cb
def target := tune s (ceiling k G)
def countA (Z) := smallCount s (k.value G) Z
def countB (Z) := largeCount s (k.value G) Z
abbrev Id (Z) :=
  ((k.net (k.size G)).Id ⊕ (unitNet s (k.formula G)).Id) ⊕
    Fin (countA k G Z) ⊕ Fin (countB k G Z)
def word (Z) : Line (Id k G Z) :=
  extend (k.line G) s (countA k G Z) (countB k G Z)
def vector (Z) : Id k G Z → ℕ :=
  Sum.elim (k.shares G) (Sum.elim (fun _ => s.a) (fun _ => s.b))

theorem limit : k.value G≤ceiling k G :=
  ((k.result G).bounded ((k.card G).trans (k.square G))).2.1

theorem shape (Z) :
    Fintype.card (Id k G Z)≤overhead k G+(countA k G Z+countB k G Z) := by
  unfold Id
  rw [Fintype.card_sum,Fintype.card_sum (α:=Fin (countA k G Z)),
    Fintype.card_fin,Fintype.card_fin]
  exact Nat.add_le_add_right ((k.card G).trans (k.square G)) _

theorem raw (Z) :
    (fun i => (vector k G Z i:ℝ))=
      Sum.elim (fun i => (k.shares G i:ℝ))
        (Sum.elim (fullAmounts s.a (countA k G Z)) (fullAmounts s.b (countB k G Z))) := by
  funext i
  rcases i with i|j|l
  · rfl
  · change (s.a:ℝ) = fullAmounts s.a (countA k G Z) j
    symm
    exact if_pos (decide_eq_true j.isLt)
  change (s.b:ℝ) = fullAmounts s.b (countB k G Z) l
  symm
  exact if_pos (decide_eq_true l.isLt)

variable {k G}
theorem prescribed (a : universal k) (l : large s (k.value G) Z) :
    Exact (∃ x,Capsule.CNF.sat G x) s (word k G Z) (k.cap G) Z
      (fun i => (vector k G Z i:ℝ)) ∧ Fintype.card (Id k G Z)≤overhead k G+Z := by
  have m := packet a G
  obtain ⟨h,e,b⟩ := choice m.fees l
  have g := complete m h (fun i => ⟨k.shares G i,rfl⟩)
  rw [e] at g
  rw [raw]
  exact ⟨g,(shape k G Z).trans (Nat.add_le_add_left b _)⟩

end Output

end
end Twin.Amount

