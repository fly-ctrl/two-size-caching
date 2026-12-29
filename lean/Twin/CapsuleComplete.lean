import Twin.CapsuleCount

namespace Twin.Capsule
open Finset Row

variable {v : ℕ}
def budget (s : Spec) (F : Formula v) := (circuit s F).path.budget s (target s F)

theorem plan (s : Spec) (F : Formula v) (x : Bits v) :
    (circuit s F).realize (capacity s v) (target s F) (F.loss x) :=
  (create s F x).witness (area s F)

theorem attain (s : Spec) {F : Formula v} {x} (a : F.sat x) :
    (circuit s F).realize (capacity s v) (target s F) 0 := by
  have h := plan s F x
  rw [Formula.loss,clean a.1,clean a.2] at h
  exact h

theorem path (s : Spec) (F : Formula v) :
    (∃ x,F.sat x) ↔ (circuit s F).path.PathYes s (capacity s v) (target s F) := by
  constructor
  · rintro ⟨x,e⟩
    have r := (attain s e).static false
    rw [zero_mul,add_zero] at r
    exact ((circuit s F).valid.bypass (inhabited s F) _ _).mp (Input.weak _ r)
  intro h
  obtain ⟨_,w⟩ := Board.decode ((circuit s F).good 0) (by rw [zero_add,area]) h
  rw [zero_add] at w
  exact sound w

theorem complete (s : Spec) (F : Formula v) :
    let A := circuit s F
    let W := A.valid.input
    let C := capacity s v
    let D := budget s F
    W.Twice s ∧ W.len=2*jobs s F ∧
    ((∃ x,F.sat x) ↔ A.path.PathYes s C (target s F)) ∧
    (∀ b, ((∃ x,F.sat x) ↔ W.CacheYes s b C D) ∧
          ((∃ x,F.sat x) ↔ W.Static s b C D)) ∧
    ∀ x, A.realize C (target s F) (F.loss x) := by
  refine ⟨(circuit s F).valid.input_twice,?_,path s F,?_,plan s F⟩
  · change ((circuit s F).out 0).N.count*2=_
    rw [(shape s F).1,Nat.mul_comm]
  intro b
  have m : (∃ x,F.sat x) → (circuit s F).valid.input.Static s b (capacity s v) (budget s F) := by
    rintro ⟨x,h⟩
    have r := (attain s h).static b
    rw [zero_mul,add_zero] at r
    exact r
  have l : (circuit s F).valid.input.CacheYes s b (capacity s v) (budget s F) → ∃ x,F.sat x :=
    fun t => (path s F).mpr (Board.relax ((circuit s F).good 0) (inhabited s F) t)
  exact ⟨⟨fun h => Input.weak _ (m h),l⟩,m,fun r => l (Input.weak _ r)⟩

def binary : Spec := ⟨1,2,1,1,by decide,by decide,by decide,by decide⟩

theorem binary_cache (F : Formula v) (b : Bool) :
    (∃ x,F.sat x) ↔ (circuit binary F).valid.input.Static binary b ((3*v+4)*2)
      (budget binary F) := ( (complete binary F).2.2.2.1 b).2

end Twin.Capsule
