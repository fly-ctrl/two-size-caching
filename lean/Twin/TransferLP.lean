import Twin.Fold

namespace Twin.Calendar
noncomputable section
open Net
variable {s : Spec} {n T C k : ℕ} {K N : Net} {f : K.Id → ℝ}

def latePlain (s : Spec) (n T : ℕ) (N : Net) :=
  ∀ r, 1 ≤ r → r ≤ n+1 → ∀ t, t ≤ T → T < t+s.y → ordinary (mode N s) r t

theorem at_end (s : Spec) (A : Tests n) :
    latePlain s n (length s A) (base s A) := by
  intro r _ _ t _ w
  apply mode_regular
  intro j a _
  have p : finish s A < j := by unfold length at w;have := pause_len s;omega
  rw [base,offer_plus,rest_offer,
    no_land ((initial s).join (middle s A)).good _ (Or.inr p),add_zero]

theorem Aligned.lifts (a : Aligned s n T N) (b : s.y+s.y ≤ T)
    (l : latePlain s n T N)
    {g : (tagged N s n T).Id → ℝ} (h : restricted n (tagged N s n T) g)
    (q : ((tagged N s n T).splitLine (width n)).forcedLP (C+s.b) g) :
    ((fold (tagged N s n T)).splitLine (n+1)).LP C g := by
  apply lift_cut (cover_good a.good) h q.1
  intro r x y t ht
  by_cases d : t+s.y ≤ T
  · exact ⟨6,le_rfl,by decide,a.gate_new q x y d⟩
  have e : t-s.y+s.y=t := by omega
  have z := a.gate_end q x y (t:=t-s.y) (by omega) (by rw [e];exact l r x y t ht (by omega))
  rw [e,a.weight_eq x y (by omega : t-s.y+s.y ≤ T)] at z
  have m : g (idx s (mode N s) N x y (by omega : t-s.y+s.y ≤ T) false) = 0 := by
    by_contra j
    obtain ⟨c,_,_,u,_⟩ := h _ j
    unfold tagged at u
    rw [idx_job] at u
    change 10*r+6=10*c+5 at u
    omega
  rw [m,add_zero] at z
  exact ⟨7,by decide,le_rfl,z⟩

theorem support_mid {L : Line K.Id} {g h : K.Id → ℝ}
    (a : restricted n K f) (u : L.box g) (v : L.box h)
    (e : ∀ i, g i+h i=f i+f i) : restricted n K g ∧ restricted n K h := by
  have both (i) (d : f i=0) : g i=0 ∧ h i=0 := by
    have := (u i).1
    have := (v i).1
    have := e i
    constructor <;> linarith
  exact ⟨fun i b => a i (fun d => b (both i d).1),fun i b => a i (fun d => b (both i d).2)⟩

theorem Aligned.opt_transfer (a : Aligned s n T N) (b : s.y+s.y ≤ T) (l : latePlain s n T N)
    {g : (tagged N s n T).Id → ℝ} (h : restricted n (tagged N s n T) g)
    {Z : ℕ} (u : s.scale*Z=T*C) (p : ((fold (tagged N s n T)).splitLine (n+1)).opt s
      (((fold (tagged N s n T)).splitLine (n+1)).LP C) Z g) :
    let L := (tagged N s n T).splitLine (width n)
    L.opt s (L.LP C) Z g ∧ L.opt s (L.forcedLP (C+s.b)) Z g := by
  have v : (tagged N s n T).Good s (width n) 0 T := cover_good a.good
  let L := (tagged N s n T).splitLine (width n)
  have pl := projects v h p.1.1
  have x : L.opt s (L.forcedLP (C+s.b)) Z g := by
    refine ⟨⟨v.word.temporary pl,?_⟩,p.2.1,fun _ d => a.paid_rows b d u⟩
    intro y z ry rz eq
    obtain ⟨i,j⟩ := support_mid h ry.1 rz.1 eq
    exact p.1.2 y z (a.lifts b l i ry) (a.lifts b l j rz) eq
  exact ⟨⟨⟨pl,fun y z i j => x.1.2 y z (v.word.temporary i) (v.word.temporary j)⟩,x.2.1,
      fun _ y => x.2.2 _ (v.word.temporary y)⟩,x⟩

end
end Twin.Calendar
