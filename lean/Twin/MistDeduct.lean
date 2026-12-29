import Twin.MistUnique

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

namespace Blend
open Capsule.Mix
variable {n : ℕ} {s : Spec} {M : Finset (Fin (n+3))} {t C : ℕ}
    {V U F : Row (n+3)}

def cut (s : Spec) (j : Fin (n+3)) : Row (n+3) := fun v => if v=j then s.a else 0
variable {i j : Fin (n+3)} (h : Profile s C V) (u : i.val<n) (l : n≤j.val)

include h in
theorem change (i j) : Change s {i,j} (V-cut s j) V (cut s j) := by
  constructor
  · intro v
    have e := s.a_le.trans (h.low v)
    unfold cut
    simp only [Pi.sub_apply]
    split <;> omega
  · intro v
    simp [cut]
    tauto
  simp [cut]

include h u in
theorem enough (j : Fin (n+3)) (t) :
    Freight s {i,j} t (V-cut s j) V := by
  have a := s.a_le
  have b := s.b_le
  have m := room s
  have hg : s.a * (2*s.m-1)+s.a=2*s.L := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by have := s.m_pos;omega),
        mul_left_comm,s.a_mul_m]
  have hw : s.b * (2*s.h)=2*s.L := by rw [mul_left_comm,s.b_mul_h]
  constructor
  · constructor
    · intro k
      have := h.low k
      simp only [Mix.first,Pi.sub_apply,cut,mem_insert,mem_singleton]
      split_ifs <;> grind
    intro k
    have := h.high k
    have := h.prior i u
    simp only [Mix.first,Pi.sub_apply,cut,mem_insert,mem_singleton]
    split_ifs <;> grind
  constructor
  · intro k
    have := h.low k
    simp only [Mix.last]
    split <;> omega
  intro k
  have := h.high k
  simp only [Mix.last]
  split <;> rw [mul_left_comm] <;> simp <;> omega

def load (s : Spec) (M : Finset (Fin (n+3))) (V U : Row (n+3)) (t) :
    (net s M t).Id → ℕ :=
  Sum.elim (Sum.elim (shares (Mix.first s M t) U) (shares (Mix.last s M t) V))
    (fun _ => s.a)

theorem units_load (s : Spec) (M : Finset (Fin (n+3))) (V U : Row (n+3)) (t) :
    units (N:=net s M t) (load s M V U t)=plan s M t U V := by
  funext k
  rcases k with (k|k)|k <;> rfl

def together :
    Ink (block s {i,j}) C V V .pair := by
  refine ⟨load s {i,j} V (V-cut s j),?_⟩
  intro t
  have e := enough h u j t
  have g := change h i j
  have l' : ∀ k:Fin (n+3),k.val<n → cut s j k=0 := by
    intro k q
    have ne : k≠j := by intro a;subst k;omega
    exact if_neg ne
  simp only [block,← add_assoc]
  change Tile (board s {i,j} t) (units (N:=net s {i,j} t) (load s {i,j} V (V-cut s j) t)) C t (finish s t) n V V .pair
  rw [units_load]
  refine ⟨e.screen,cover e g h.total,rows e g l',unique ?_ ?_⟩
  · intro k q
    by_cases a : k=j
    · subst k
      simp [Mix.first,cut,Nat.dvd_sub (h.small _) (dvd_refl s.a)]
    have b : k≠i := fun m => by subst k; omega
    simp [Mix.first,cut,a,b,h.fixed k q]
  intro k q
  simp only [Mix.last]
  split
  · exact h.fixed k q
  exact h.small k
end Blend

end
end Twin.Mist
