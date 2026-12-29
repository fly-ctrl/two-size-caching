import Twin.SeamBerths

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {N : Net} {s : Spec} {T C : ℕ} {p q : N.Pick}
variable {i j d e W n : ℕ} {x y : Fin T → ℕ}
variable {t U V D B l m h : ℕ}

def busy (N : Net) (p : N.Pick) (t d : ℕ) :=
  (univ.filter fun i => p i=true ∧ ((N.job i).l ≤ t ∧ t<(N.job i).r) ∧
    (N.job i).d=d).image N.num.code

def gaps (N : Net) (p : N.Pick) (t d m : ℕ) :=
  range (N.count*m) \ busy N p t d

theorem in_busy {k : N.Id} (u : p k=true) (a : overlap N t k) (e : (N.job k).d=d) :
    N.num.code k ∈ busy N p t d :=
  mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,u,a,e⟩,rfl⟩

theorem busy_le (N : Net) (p : N.Pick) (t d) : (busy N p t d).card ≤ N.count := by
  unfold busy
  rw [card_image_of_injective _ N.num.unique]
  exact (card_filter_le ..).trans (card_univ.le)

theorem occupied (N : Net) (p : N.Pick) (t d m) (g : 0<m) :
    (gaps N p t d m).card + (busy N p t d).card=N.count*m := by
  unfold gaps
  have b : busy N p t d ⊆ range (N.count*m) := by
    intro i h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (lt_of_lt_of_le (N.num.bound k) (Nat.le_mul_of_pos_right _ g))
  rw [card_sdiff_add_card_eq_card b,card_range]

theorem occupied_space (u : Gap.Pair.Straight N s T) (p : N.Pick) (t : ℕ) :
    s.a*(busy N p t s.a).card+s.b*(busy N p t s.b).card=N.level p t := by
  unfold busy Net.level Net.eval
  rw [card_image_of_injective _ N.num.unique,card_image_of_injective _ N.num.unique,
    card_filter,card_filter,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases u.good.sizes i with k|k <;> cases b : p i <;>
    simp [k,s.hab.ne,s.hab.ne']

theorem vacant_space (u : Gap.Pair.Straight N s T) (p : N.Pick) (t : ℕ) :
    s.a*(gaps N p t s.a s.m).card+s.b*(gaps N p t s.b s.h).card+
      N.level p t = N.count*s.L + N.count*s.L := by
  rw [← occupied_space u]
  have a := congrArg (s.a*·) (occupied N p t s.a s.m s.m_pos)
  have b := congrArg (s.b*·) (occupied N p t s.b s.h s.h_pos)
  rw [mul_add,mul_left_comm s.a,s.a_mul_m] at a
  rw [mul_add,mul_left_comm s.b,s.b_mul_h] at b
  omega

end
end Twin.Seam
