import Twin.CollarResult

namespace Twin.Collar
open Finset Direct

namespace Small
open Poly
variable {I : Type} [Fintype I] {s : Spec} {C : ℕ} {W : Input I}

theorem one {x : Inventory I} (a : C<2*s.a) (sizes : ∀ i,s.size (W.size i))
    (r : W.Run true C x) (t : Fin W.len) (i : I) (v : x (t.val+1) i=true) :
    i=W.req t := by
  classical
  by_contra h
  let f := fun j => if true=true ∧ j=W.req t ∨ x (t.val+1) j=true then W.size j else 0
  have e : f i + f (W.req t) ≤ W.usage true x t := by
    have q := sum_le_sum_of_subset_of_nonneg (f:=f) (subset_univ ({i,W.req t} : Finset I))
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair h] at q
    exact q
  rw [show f i=W.size i from if_pos (.inr v),show f (W.req t)=W.size (W.req t)
    from if_pos (.inl ⟨rfl,rfl⟩)] at e
  have g := e.trans (r.space t)
  have low (j) : s.a≤W.size j := by
    rcases sizes j with l|l
    · exact l.ge
    exact s.hab.le.trans l.ge
  have l := low i
  have u := low (W.req t)
  omega

variable (W) [DecidableEq I]
def last : Inventory I
  | 0,_ => false
  | u+1,i => if l : u<W.len then decide (i=W.req ⟨u,l⟩) else false

omit [Fintype I] in
theorem after (t : Fin W.len) (i : I) :
    last W (t.val+1) i=true ↔ i=W.req t := by
  rw [last,dif_pos t.isLt,decide_eq_true_eq]

omit [Fintype I] in
theorem placed (g : s.b≤C) (sizes : ∀ i,s.size (W.size i)) :
    W.Places true (last W) C (fun _ => 0) := by
  have q (t : Fin W.len) (i : I) (z : W.needs true (last W) t i) : i=W.req t :=
    z.elim And.right ((after W t i).mp)
  exact ⟨fun _ i _ => ⟨dvd_zero _,by rw [zero_add]; exact (s.small (sizes i)).trans g⟩,
    fun t i j ne a b => (ne ((q _ _ a).trans (q _ _ b).symm)).elim⟩

theorem run (g : s.b≤C) (sizes : ∀ i,s.size (W.size i)) : W.Run true C (last W) :=
  ⟨fun _ => rfl,fun t i z => .inl ((after W t i).mp z),Capsule.counted (placed W g sizes)⟩
end Small

end Twin.Collar
