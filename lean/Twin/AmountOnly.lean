import Twin.AmountAny

namespace Twin.Amount
open Finset Capsule Row Seam Line
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {q : J → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}

theorem less (w : L.Word s) (p r : I → Bool) (b : L.Fits p C)
    (f : L.Fits r C) (e : L.value s p=X)
    (u : ∀ x,L.LP C x → L.profit s x≤X) :
    L.value s r ≤ X ∧ allowed s (X-L.value s r) := by
  subst X
  have z := u _ ((L.binary _).mpr f)
  rw [w.binary_profit,Nat.cast_le] at z
  exact ⟨z,allowed.sub (w.path_spectrum b f u) z⟩

theorem boundary {F : Formula v} {q : I → Bool}
    (h : Dock s L (capacity s v) n p q) (a : begins F) (c : ∃ y,F.sat y) :
    sumFee s (optimum L s p F) ∧
    ∀ r,(wire L n s F).Fits r (capacity s v) →
        allowed s (optimum L s p F-(wire L n s F).value s r) := by
  obtain ⟨y,g⟩ := c
  obtain ⟨z,d,m,t⟩ := housed s g
  let M := (body s F).path
  let B := capacity s v
  have k : M.Fits z B :=
    fit (body s F).valid (from_house ((body s F).good 0) m.toStored)
  have tz : M.value s z=target s F := t
  refine ⟨add_sum (value_sum L s p) (tz ▸ value_sum M s z),?_⟩
  intro r e
  let u : I → Bool := r ∘ Sum.inl
  let j : chosen s F := r ∘ Sum.inr
  obtain ⟨l,f⟩ := (h.joint F).pull (((wire L n s F).binary _).mpr e)
  obtain ⟨_,ph,_⟩ := h.red
  obtain ⟨q,t⟩ := less h.word p u (fit h.word ph) ((L.binary u).mp l) rfl h.best
  obtain ⟨b,w⟩ := less (body s F).valid z j k ((M.binary j).mp f) tz (optimal s a).1.2.2
  rw [wire,value_add,optimum]
  change allowed s (L.value s p+target s F-(L.value s u+M.value s j))
  change M.value s j≤target s F at b
  rw [show L.value s p+target s F-(L.value s u+M.value s j)=
    L.value s p-L.value s u+(target s F-M.value s j) by omega]
  exact t.add w

open Capsule.CNF
variable {k : Kit s}

structure SourcePlan (P : Prop) (s : Spec) (L : Line I) (C Z : ℕ) (x : I → ℝ) : Prop where
  actual : Outcome P s L C Z x
  fees : sumFee s Z
  losses : ∀ p,L.Fits p C → allowed s (Z-L.value s p)
  offers : ∀ d∈list s,plan L s C Z d
  space : s.b≤C

theorem packet (u : universal k) (G : Source v) :
    SourcePlan (∃ x,sat G x) s (k.line G) (k.cap G) (k.value G)
      (fun i => (k.shares G i:ℝ)) := by
  have h := boundary (k.core _ (k.enough G)).1 (Key.frontier (Key.pad G k.n))
    (Key.easy (Key.pad G k.n))
  exact ⟨k.result G,h.1,h.2,fun _ m => basic u G m,s.b_le.trans
    (Nat.le_mul_of_pos_left _ (by omega))⟩

end
end Twin.Amount

