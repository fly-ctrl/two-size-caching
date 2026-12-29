import Twin.Monotone

namespace Twin.Calendar
open Net Finset

variable {n T : ℕ} {N : Net} {s : Spec}

/-- At least one marker event of either parity at every cut on each date. -/
theorem marker_date (N : Net) (s : Spec) (b : s.y+s.y ≤ T) {t : ℕ} (h : t ≤ T)
    (c : Fin (n+1)) (z : Bool) :
    ∃ l : Fin (T+1-s.y), ∃ w : Bool,
      let i := (TagId N s n T c l z,w)
      day (tagged N s n T) i = t ∧ 10*(c.val+1) ≤ slot (tagged N s n T) i ∧
      slot (tagged N s n T) i < 10*(c.val+2) ∧
      (t+s.y ≤ T → 10*(c.val+1)+6 ≤ slot (tagged N s n T) i) := by
  by_cases g : t+s.y ≤ T
  · refine ⟨⟨t,by omega⟩,false,rfl,?_⟩
    have h : 6 ≤ bit z ∧ bit z ≤ 7 := by unfold bit; split <;> omega
    change 10*(c.val+1) ≤ 10*(c.val+1)+bit z ∧ 10*(c.val+1)+bit z < _ ∧
        (_ → _ ≤ 10*(c.val+1)+bit z)
    omega
  refine ⟨⟨t-s.y,by omega⟩,true,?_⟩
  let q := old (mode N s) (c.val+1) (t-s.y+s.y) z
  have : q ≤ 9 := old_small _ _ _ _
  change t-s.y+s.y=t ∧ 10*(c.val+1) ≤ 10*(c.val+1)+q ∧ 10*(c.val+1)+q < _ ∧ _
  exact ⟨by omega,by omega,by omega,fun p => (g p).elim⟩

def outer (c : Fin (n+1)) (j : Fin n) : Fin (n+1) :=
  ⟨if j.val < c.val then j.val else j.val+1,by split <;> omega⟩

theorem omitOne (c : Fin (n+1)) : Function.Injective (outer c) := by
  intro i j e
  apply Fin.ext
  have u := congrArg Fin.val e
  simp only [outer] at u; split_ifs at u <;> omega

namespace Aligned
variable (a : Aligned s n T N) (b : s.y+s.y ≤ T) (early : Early s N T)
include a early

theorem target_cut (i : (tagged N s n T).Id) :
    let e := (tagged N s n T).job i
    ∃ c : Fin (n+1), 10*(c.val+1) ≤ e.j ∧
      (e.i < 10*(c.val+2) ∨ (e.l+s.y ≤ T ∧ e.i < 10*(c.val+2)+6)) := by
  rcases i with i|⟨⟨j,l⟩,z⟩
  · change ∃ c : Fin (n+1), 10*(c.val+1) ≤ (N.job i).j ∧
      ((N.job i).i < 10*(c.val+2) ∨ ((N.job i).l+s.y ≤ T ∧ (N.job i).i < 10*(c.val+2)+6))
    rcases a.street i with ⟨x,_,_,g,h⟩|⟨x,_,_,g,h⟩
    · exact ⟨⟨x-1,by omega⟩,by dsimp;omega⟩
    have := early i (mobile g)
    have := a.good.bounds i
    exact ⟨⟨x-1,by omega⟩,by dsimp;omega⟩
  refine ⟨j,?_,Or.inl ?_⟩
  · exact Nat.le_add_right _ _
  change 10*(j.val+1)+bit z < 10*(j.val+2)
  unfold bit; split <;> omega

include b in
theorem sandwich (i : (tagged N s n T).Id) :
    ∃ c : Fin (n+1), ∀ j : Fin n × Bool,
      ∃ l : Fin (T+1-s.y), ∃ w : Bool,
      let D := tagged N s n T
      let q := (TagId N s n T (outer c j.1) l j.2,w)
      place D (width n) (i,false) < place D (width n) q ∧
      place D (width n) q < place D (width n) (i,true) := by
  obtain ⟨c,g,u⟩ := a.target_cut early i
  let D := tagged N s n T
  have m : D.Good s (width n) 0 T := cover_good a.good
  have bounds := m.bounds i
  have l : day D (i,false) = (D.job i).l := rfl
  have r : day D (i,true) = (D.job i).r := rfl
  have x : slot D (i,false) = (D.job i).i := rfl
  have y : slot D (i,true) = (D.job i).j := rfl
  refine ⟨c,?_⟩
  rintro ⟨j,z⟩
  let k := outer c j
  change 10*(c.val+1) ≤ (D.job i).j at g
  change (D.job i).i < 10*(c.val+2) ∨
    ((D.job i).l+s.y ≤ T ∧ (D.job i).i < 10*(c.val+2)+6) at u
  by_cases e : j.val < c.val
  · have f : k.val<c.val := by simp [k,outer,e]
    obtain ⟨v,w,h,_,d,_⟩ := marker_date N s b bounds.2.2 k z
    refine ⟨v,w,place_day m ?_,before_of_slot m _ _ ?_ ?_⟩
    · exact l.trans_lt (bounds.2.1.trans_eq h.symm)
    · exact (h.trans r.symm).le
    exact d.trans_le (le_trans (by omega) (g.trans_eq y.symm))
  have f : c.val<k.val := by simp [k,outer,e];omega
  obtain ⟨v,w,h,p,_,d⟩ := marker_date N s b (bounds.2.1.le.trans bounds.2.2) k z
  refine ⟨v,w,before_of_slot m _ _ (l.trans h.symm).le ?_,place_day m ?_⟩
  · rcases u with o|⟨q,o⟩
    · exact x.trans_lt (o.trans_le ((show 10*(c.val+2) ≤ 10*(k.val+1) by omega).trans p))
    exact x.trans_lt (o.trans_le ((show 10*(c.val+2)+6 ≤ 10*(k.val+1)+6 by omega).trans (d q)))
  exact h.trans_lt (bounds.2.1.trans_eq r.symm)

end Aligned
end Twin.Calendar
