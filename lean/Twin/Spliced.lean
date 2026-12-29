import Twin.Branches

namespace Twin.Gap.Branch
noncomputable section
open Series Line

variable {n : ℕ} (s : Spec) (F : ℕ → Graph n) (k r : ℕ)
variable (N : Net) (T : ℕ)

def graph := N.splice (jobs s F k r) T
def line := (graph s F k r N T).splitLine (width n k)
def ceiling (R : N.Pick) := N.gain s R + Z s F k r

theorem single_gap (hk : 2 ≤ k) (hr : 0 < r)
    {p : (jobs s F k r).Pick}
    (a : ((jobs s F k r).splitLine (width n k)).Fits p (k*s.L)) :
    (jobs s F k r).gain s p + least s ≤ Z s F k r ∨
    (jobs s F k r).gain s p = Z s F k r := by
  obtain ⟨q,b,w,_⟩ := reserve s F k r hk hr
  have h : (jobs s F k r).gain s p ≤ Z s F k r := Series.bound _ _ _ _ a
  rcases h.eq_or_lt with z|z
  · exact Or.inr z
  have o := (indices s (sides F k) k r).path_spectrum b a (fun _ x => by
    change _ ≤ ((jobs s F k r).gain s q:ℝ)
    rw [w]
    exact (valid s _ _ _).lp_upper (Series.area s (sides F k) k r) x)
  change Spectrum s (↑((jobs s F k r).gain s q) - ↑((jobs s F k r).gain s p)) at o
  rw [w] at o
  exact Or.inl (Gap.strict o z)

variable {s k N T} {δ : ℕ} {R Q : N.Pick} (u : Panel s k δ T N R Q)
include u

theorem ordered :
    (graph s F k r N T).Ordered s (width n k)
      (T + terminal s 0 (blocks s (sides F k) k 0 r)) :=
  Net.splice_order u.order (valid s (sides F k) k r).ordered (width_ge (n:=n) k)

theorem vertex (h : k*s.m ≤ Wrap.slots n k) (hr : 0 < r) :
    let y := Sum.elim ((N.splitLine 2).units R) (point s (sides F k) k r h)
    let L := line s F k r N T
    L.opt s (L.LP (k*s.L)) (ceiling s F k r N R) y := by
  apply Net.splice_opt u.order (valid s (sides F k) k r).ordered (width_ge (n:=n) k) u.red_fit u.red_upper _
    (Series.optimum s (sides F k) k r h hr)
  intro j hj
  have e := first_ticket s (Track.tracks s 0 (blocks s (sides F k) k 0 r))
    (Sequence.ends s 0 _) (Reduction.activeSet s k h) j hj
  have d : (N.load R T j:ℝ)+s.a ≤ ((k*s.L:ℕ):ℝ) := by exact_mod_cast u.red j hj
  exact (add_le_add_right e _).trans d

theorem fallback_value (hk : 2 ≤ k) (hr : 0 < r) :
    let L := line s F k r N T
    ∃ p, L.Fits p (k*s.L) ∧ L.value s p + δ = ceiling s F k r N R := by
  obtain ⟨p,h,g,t⟩ := reserve s F k r hk hr
  let v : (graph s F k r N T).Pick := Sum.elim Q p
  refine ⟨v,?_,?_⟩
  · apply (Net.splice_fit u.order (valid s (sides F k) k r).ordered (width_ge (n:=n) k) _).mpr
    exact ⟨u.blue_fit,h,fun j a =>
      (Nat.add_le_add_left (t j a) _).trans (u.blue j a)⟩
  · have e : (line s F k r N T).value s v = N.gain s Q + (jobs s F k r).gain s p :=
      Net.splice_value (N:=N) (M:=jobs s F k r) T _ s v
    change (line s F k r N T).value s v + δ = _
    rw [e,g,ceiling,u.cost]
    omega

theorem affirmative (hk : 2 ≤ k) (hr : 0 < r) (a : Has s F k r) :
    let L := line s F k r N T
    ∃ p, L.Fits p (k*s.L) ∧ L.value s p = ceiling s F k r N R := by
  obtain ⟨p,h,g,t⟩ := open_real s F k r hk hr a
  let v : (graph s F k r N T).Pick := Sum.elim R p
  refine ⟨v,?_,?_⟩
  · apply (Net.splice_fit u.order (valid s (sides F k) k r).ordered (width_ge (n:=n) k) _).mpr
    refine ⟨u.red_fit,h,fun j l => ?_⟩
    change N.load R T j + (jobs s F k r).load p 0 j ≤ k*s.L
    rw [t j l,add_zero]
    exact (Nat.le_add_right _ _).trans (u.red j l)
  · have e : (line s F k r N T).value s v = N.gain s R + (jobs s F k r).gain s p :=
      Net.splice_value (N:=N) (M:=jobs s F k r) T _ s v
    exact e.trans (congrArg (N.gain s R + ·) g)

theorem alternative (hk : 2 ≤ k) (hr : 0 < r) (p : (graph s F k r N T).Pick)
    (a : (line s F k r N T).Fits p (k*s.L)) :
    (line s F k r N T).value s p + least s ≤ ceiling s F k r N R ∨
    (line s F k r N T).value s p = ceiling s F k r N R ∧ Has s F k r := by
  obtain ⟨c,d,f⟩ := (Net.splice_fit u.order (valid s (sides F k) k r).ordered (width_ge (n:=n) k) p).mp a
  let m : N.Pick := p ∘ Sum.inl
  let j : (jobs s F k r).Pick := p ∘ Sum.inr
  have small : (line s F k r N T).value s p = N.gain s m + (jobs s F k r).gain s j :=
    Net.splice_value (N:=N) (M:=jobs s F k r) T _ s p
  rw [small,ceiling]
  have ff : N.load m T 1 + (jobs s F k r).load j 0 1 ≤ k*s.L := f 1 (by decide)
  have g := single_gap s F k r hk hr (p:=j) d
  rcases u.shortfall m c with l|⟨l,t⟩
  · left
    rcases g with g|g <;> omega
  · rcases g with g|g
    · left
      omega
    · exact Or.inr ⟨by omega,back s F k r hk hr (p:=j) d g (by omega)⟩

end
end Twin.Gap.Branch
