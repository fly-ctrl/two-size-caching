import Twin.RaysAccounts

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

open Capsule.Mix Turn
variable {M : Finset (Fin n)} {t : ℕ} {p : (net s M t).Pick}

def together (s : Spec) (M : Finset (Fin n)) (t : ℕ) (p : (net s M t).Pick)
    (r : ℕ) := part s M t (z s M t p) (t+s.x) r+part s M t (w s M t p) (t+s.y) r

theorem multiple (ne : s.x≠s.y) (r) : s.a ∣ together s M t p r := by
  have k (i) : i∈M → s.a ∣ z s M t p i := by
    intro h
    have q := (Mix.first s M t).row_dvd (left s M t p) i
    simp only [Mix.first,h,↓reduceIte] at q
    exact q
  unfold together part
  apply dvd_add
  · apply dvd_sum
    intro i _
    split
    next h =>
      apply k
      by_contra a
      have := h.1
      rw [Mix.mid,if_neg a] at this
      omega
    exact dvd_zero _
  apply dvd_sum
  intro i _
  split
  next h =>
    apply (ordinary s M t p _).2
    intro a
    have := h.1
    rw [Mix.mid,if_pos a] at this
    omega
  exact dvd_zero _

theorem carry (ne : s.x≠s.y)
    (q : Charge s (net s M t) p C t (Mix.finish s t) D) (r) :
    let Z := together s M t p r
    let F := C-head s M t p
    let M' := C-center s M t p
    Z ≤ pre (z s M t p) r + (if s.y<s.x then F else M') ∧
      pre (w s M t p) r ≤ Z+s.a+(if s.y<s.x then M' else F) := by
  have := s.hx
  have := s.hy
  have a : t<t+s.x := by omega
  have b : t+s.x<Mix.finish s t := by unfold Mix.finish;omega
  have f := q.account _ a b r
  rw [starts_mid _ _ _ _ a,stops_mid _ _ _ _ b,if_pos rfl,gaps _ _ _ _ _ a b (.inl rfl)] at f
  have m : t<t+s.y := by omega
  have o : t+s.y<Mix.finish s t := by unfold Mix.finish;omega
  have g := q.account _ m o r
  rw [starts_mid _ _ _ _ m,stops_mid _ _ _ _ o,if_neg (by omega),
      gaps _ _ _ _ _ m o (.inr rfl)] at g
  dsimp only [together]
  rw [← part_join s M t _ r ne,← part_join s M t _ r ne]
  have h := delta_le s M t p
  split <;> split_ifs at f g <;> omega

end Border

end

end Twin.Rays
