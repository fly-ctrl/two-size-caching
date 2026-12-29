import Twin.Witness

namespace Twin.Calendar
open Net

variable {s : Spec} {n T C u v : ℕ} {N : Net}

theorem readout (a : ∀ i, Street n (N.job i)) (b : N.Good s (width n) 0 T)
    {f : (cover s n T (mode N s) N).Pick}
    (q : ((cover s n T (mode N s) N).splitLine (width n)).Possible true f (C+s.b))
    (g : T*C ≤ s.scale * (cover s n T (mode N s) N).gain s f)
    (l : s.y+s.y ≤ u) (h : v+s.y+s.y ≤ T) (_e : u ≤ v) :
    Observed s n C N (f ∘ Sum.inl) (book (cover s n T (mode N s) N) f) u v := by
  have hy := s.hy
  have all := cover_good (m:=mode N s) b
  rw [all.area] at g
  have t := tail a b q (mode_tail s a) (by omega)
  have kind := way (s:=s) (T:=T) (m:=mode N s) a
  have good := fun i => (all.bounds i).2.1
  constructor
  · intro r lr hr i li hi zz
    have regular := mode_regular (t:=i) zz
    have low := new_limit a b q lr (by omega) (t:=i) (by omega)
    have up := old_limit a b q lr (by omega) (t:=i-s.y) (by omega)
      (by rw [Nat.sub_add_cancel (by omega)]; exact regular)
    rw [Nat.sub_add_cancel (by omega)] at up
    have start := new_plain kind good (by omega : s.y ≤ i) f regular
    have stop := old_plain_bound kind good (by omega : s.y ≤ i) f regular
    have stale := fresh_landing f r i
    rw [zz i (by omega) le_rfl] at stale
    have full := t.filled g (i-1) (by omega) (by omega)
    unfold All at low up full
    dsimp only [Log.ordinary,book]
    omega
  · intro r lr hr i li hi
    have low := new_limit a b q lr (by omega) (t:=i) (by omega)
    have full := t.filled g (i-1) (by omega) (by omega)
    have up := new_stale kind good (by omega : s.y ≤ i) f r
    have stale := fresh_landing f r i
    unfold All at low full
    dsimp only [book]
    omega
  · exact book_divisible kind
  · intro r i li hi
    exact (front_top f r i).trans_eq (t.filled g i (by omega) (by omega))
  · exact front_zero kind f
  · exact fun r i _ _ => quantized f r i
  · intro i li hi clean
    have clear := clean_tags (t:=i) f (by
      intro r lr hr j lj hj
      by_cases a : r ≤ n
      · exact clean r lr a j lj hj
      have eq : r=n+1 := by omega
      subst r
      obtain ⟨p,m⟩ := t.absent g j (by omega) (by omega)
      unfold pair
      unfold All at p m
      rw [p,m,add_zero])
    have full := t.filled g i (by omega) (by omega)
    change ((N.plus (tags s n T (mode N s))).level f i = C) at full
    erw [level_plus,clear,add_zero] at full
    refine ⟨full,fun r => ?_⟩
    have c := Nat.eq_zero_of_le_zero ((front_top (N:=tags s n T (mode N s))
       (f ∘ Sum.inr) r i).trans_eq clear)
    change front (N.plus (tags s n T (mode N s))) f r i = _
    erw [front_plus,c,add_zero]
    rfl

end Twin.Calendar
