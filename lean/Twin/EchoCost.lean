import Twin.Whole

namespace Twin.Echo
open Line
variable {I : Type} [Fintype I] {d R C Z : ℕ} {L : Line I} {s : Spec}
variable (a : L.Word s) {f : Bool} {p : Id I d R → Bool}

def Covered (s : Spec) (R : ℕ) := 0 < R ∧ s.ca ≤ R*s.cb

theorem Covered.bound (h : Covered s R) {d} (u : s.size d) : s.fee d ≤ R*s.cb := by
  rcases u with rfl|rfl
  · rw [s.fee_a]
    exact h.2
  rw [s.fee_b]
  exact Nat.le_mul_of_pos_left _ h.1

theorem Enough.covered (h : Enough s R) : Covered s R := by
  have q : s.ca*s.a ≤ R*s.cb*s.a := by
    rw [mul_comm s.ca]
    exact (Nat.mul_le_mul_right _ s.hab.le).trans ((enough_iff _ _).mp h)
  have e := Nat.le_of_mul_le_mul_right q s.ha
  refine ⟨?_,e⟩
  have := s.hca
  by_contra! t
  rw [show R=0 by omega,zero_mul] at e
  omega

include a

theorem fix_whole (hd : 0 < d) (g : Covered s R)
    (h : (line d R L s).Possible f p (width s d C)) :
    let z := L.drop C (p ∘ Sum.inl)
    L.Fits z C ∧ (line d R L s).value s p ≤ L.value s z + totalFee s I d R := by
  let q := p ∘ Sum.inl
  have paid_back : L.value s q ≤ L.value s (L.drop C q) + extra p s := by
    rw [Line.value,Line.value,extra,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases b : L.useAt q (L.l i) ≤ C
    · simp [Line.drop,b]
    have x := (g.bound (a.sizes i)).trans (charged a hd h i (not_le.mp b))
    split_ifs <;> omega
  have e : (line d R L s).value s p + extra p s = L.value s q + totalFee s I d R :=
    balances _ _ _
  have hq : (line d R L s).value s p ≤ L.value s (L.drop C q) + totalFee s I d R := by omega
  exact ⟨L.drop_fits C q,hq⟩

theorem same_target (f : Bool) (hd : 0 < d) (g : Covered s R) :
    L.PathYes s C Z ↔
      ∃ p, (line d R L s).Possible f p (width s d C) ∧
        Z+totalFee s I d R ≤ (line d R L s).value s p := by
  constructor
  · rintro ⟨q,h,u⟩
    exact ⟨_,raise a _ _ _ hd h,by rw [take_all]; exact Nat.add_le_add_right u _⟩
  · rintro ⟨p,z,w⟩
    obtain ⟨b,q⟩ := fix_whole a hd g z
    exact ⟨_,b,Nat.le_of_add_le_add_right (w.trans q)⟩

theorem decisions (f : Bool) (ne : Nonempty I) (hd : 0 < d) (g : Covered s R) :
    let M := line d R L s
    let u := (word d R a).input
    u.Twice s ∧
      (L.PathYes s C Z ↔ u.CacheYes s f (width s d C) (M.budget s (Z+totalFee s I d R))) :=
  ⟨(word d R a).input_twice,(same_target a f hd g).trans
    ((word d R a).cache_iff (ne.map Sum.inl) _ _ _).symm⟩

theorem transfer {P : Prop} (f : Bool) (hd : 0 < d) (g : Covered s R)
    (q : L.Window s (fun u => L.Fits u C) Z P) :
    let M := line d R L s
    M.Window s (fun u => M.Possible f u (width s d C)) (Z+totalFee s I d R) P := by
  refine ⟨q.allowance.trans (Nat.le_add_right _ _),?_,?_,?_,?_⟩
  · obtain ⟨p,h,t⟩ := q.incumbent
    exact ⟨_,raise a _ _ _ hd h,by rw [take_all,add_right_comm,t]⟩
  · intro j
    obtain ⟨p,h,t⟩ := q.yes j
    exact ⟨_,raise a _ _ _ hd h,by rw [take_all,t]⟩
  · intro p h
    obtain ⟨b,w⟩ := fix_whole a hd g h
    exact w.trans (Nat.add_le_add_right (q.high _ b) _)
  intro j p h
  obtain ⟨b,w⟩ := fix_whole a hd g h
  have := q.no j _ b
  omega

end Twin.Echo
