import Twin.RaysShared

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

variable {I : Type} [Fintype I] {L : Line I} {C U V : ℕ} {P : Prop} {r : Bool}

def volume (L : Line I) (p : I → Bool) := ∑ i,if p i then L.size i else 0

def number (L : Line I) (d : ℕ) (p : I → Bool) :=
  (univ.filter (fun i => L.size i=d ∧ p i=true)).card

theorem sizeCash (L : Line I) (p : I → Bool) : mass L (L.units p) = (volume L p:ℝ) := by
  simp [mass,volume,Line.units]

theorem numCash (h : L.Word s) (p : I → Bool) (d) :
    hits L d (L.units p)=(number L d p:ℝ) := by
  have f : number L d p = ∑ i,if L.size i=d ∧ p i=true then (1:ℕ) else 0 := by
    rw [← sum_filter]
    simp [number]
  rw [f,hits,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  have a : 0<(L.size i:ℝ) := Nat.cast_pos.mpr (s.pos (h.sizes i))
  by_cases e : L.size i=d <;> cases q : p i <;> simp [e,q,Line.units]
  exact e ▸ (s.pos (h.sizes i)).ne'

def E (L : Line I) (s : Spec) (U V : ℕ) (p : I → Bool) :=
  complete s U V-volume L p

def K (L : Line I) (s : Spec) (r : Bool) (U V : ℕ) (p : I → Bool) :=
  high r U V-number L (high r s.a s.b) p

variable (reg : Region P s L C U V) (d : pays s r) {p : I → Bool} (f : L.Fits p C)

include reg d f
theorem natural :
    volume L p≤complete s U V ∧ number L (high r s.a s.b) p≤high r U V := by
  have a := both reg d _ ((L.binary _).mpr f)
  rw [room,count,sizeCash,numCash (reg _ (.self s)).word,sub_nonneg,sub_nonneg,
    Nat.cast_le,Nat.cast_le] at a
  exact a

theorem real :
    room L s U V (L.units p)=(E L s U V p:ℝ) ∧
    count L s r U V (L.units p)=(K L s r U V p:ℝ) := by
  have a := natural reg d f
  rw [E,K,room,count,sizeCash,numCash (reg _ (.self s)).word,Nat.cast_sub a.1,
    Nat.cast_sub a.2]
  exact ⟨rfl,rfl⟩

end Axis

end

end Twin.Rays
