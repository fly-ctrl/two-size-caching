import Twin.MistCover

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

namespace Blend
open Capsule.Mix
variable {n : ℕ} {s : Spec} {M : Finset (Fin (n+3))} {t C : ℕ}
    {V U F : Row (n+3)}

theorem rows (h : Freight s M t U V) (d : Change s M U V F)
    (m : ∀ i : Fin (n+3),i.val<n → F i=0) :
    Mist.rows (net s M t) (plan s M t U V) t (finish s t) n V V := by
  refine ⟨starts_bound h d,?_,fun r => (exit _ _ _ _ _ _ r).trans (h.deliver.read r)⟩
  intro r e
  rw [plan,entry,h.ship.read,if_neg (by omega),add_zero,pre,pre]
  congr 1
  apply sum_congr rfl
  intro i _
  split
  next z => simpa only [m i (z.trans_le e),add_zero] using d.add i
  exact rfl

theorem unique (a : ∀ i : Fin (n+3), n≤i.val → ((Mix.first s M t).task i).d ∣ U i)
    (b : ∀ i : Fin (n+3), n≤i.val → ((Mix.last s M t).task i).d ∣ V i) :
    rigid (net s M t) (plan s M t U V) t (finish s t) n .pair := by
  intro f g p q
  let A : Vector (Mix.first s M t).net := f ∘ Sum.inl ∘ Sum.inl
  let B : Vector (Mix.last s M t).net := f ∘ Sum.inl ∘ Sum.inr
  have pa : pin _ U A := fun i j => g.fixed (.inl (.inl ⟨i,j⟩))
  have pb : pin _ V B := fun i j => g.fixed (.inl (.inr ⟨i,j⟩))
  have m : f (.inr ())=0 := g.fixed _ (.inr rfl)
  have r : pair s M t A B 0=f := m ▸ lift s M t f
  have x : A=0 := by
    apply pa.close a
    intro u e
    have y := entry s M t A B 0 u
    rw [r,p _ e,ite_self,add_zero] at y
    exact y.symm
  have y : B=0 := by
    apply pb.close b
    intro u e
    have z := exit s M t A B 0 u
    rw [r,q _ e] at z
    exact z.symm
  rw [← r,x,y]
  funext i
  rcases i with (i|i)|i <;> rfl
end Blend

end
end Twin.Mist

