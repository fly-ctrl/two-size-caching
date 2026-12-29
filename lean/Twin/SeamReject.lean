import Twin.SeamChoice

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Line
variable {I J : Type} [Fintype I] [Fintype J]
    {s : Spec} {L : Line I} {M : Line J} {n m C : ℕ}

namespace Dock
variable {v : ℕ} {F : Formula v} {p q : I → Bool}
variable (h : Dock s L (capacity s v) n p q)
include h

theorem cannot (a : begins F) (b : ∃ x,F.sat x)
    (r : (I ⊕ (unitNet s F).Id) → Bool) (f : (wire L n s F).Fits r (capacity s v)) :
    (wire L n s F).value s r + Gap.least s≤optimum L s p F ∨ signedOff F := by
  obtain ⟨w,y⟩ := b
  obtain ⟨z,d,m,t⟩ := housed s y
  let M := (body s F).path
  let Z := target s F
  let X := L.value s p
  let u : I → Bool := r ∘ Sum.inl
  let j : chosen s F := r ∘ Sum.inr
  have o := h.joint F
  have i := ((wire L n s F).binary _).mpr f
  obtain ⟨g,b⟩ := o.pull i
  have l : L.Fits u (capacity s v) := (L.binary _).mp g
  have k : M.Fits j (capacity s v) := (M.binary _).mp b
  have z' : M.Fits z (capacity s v) := fit (body s F).valid
    (from_house ((body s F).good 0) m.toStored)
  obtain ⟨_,ph,_⟩ := h.red
  have left := loss h.word p u (fit h.word ph) l rfl h.best
  have right := loss (body s F).valid z j z' k t (optimal s a).1.2.2
  rw [wire,value_add,optimum]
  change L.value s u+M.value s j+Gap.least s≤X+Z ∨ _
  change L.value s u=X ∨ L.value s u+Gap.least s≤X at left
  change M.value s j=Z ∨ M.value s j+Gap.least s≤Z at right
  rcases left with l'|l'
  · rcases right with k'|k'
    · right
      have se := o.meet i
      change back L n (L.units u)+front M (Seam.split s F) (M.units j)≤_ at se
      have ll := h.late u l l'.ge
      have r : ((unitNet s F).starts j 0 1:ℝ) < ((2*s.L:ℕ):ℝ) := by
        rw [← input_level]
        change front M (Seam.split s F) (M.units j) < _
        linarith
      have j' : (unitNet s F).Packed j (capacity s v) 0 (body s F).duration := by
        apply ((readable s F).packed_iff j).mpr
        refine ⟨Capsule.Board.fits (readable s F) k,?_⟩
        rw [term,mul_comm _ s.scale]
        exact Nat.mul_le_mul_left _ k'.ge
      exact locked a j' (Nat.cast_lt.mp r)
    left
    omega
  left
  omega
end Dock

end
end Twin.Seam

