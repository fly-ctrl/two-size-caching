import Twin.SlotsAt

namespace Twin.Calendar
open Net

variable {s : Spec} {n T : ℕ} {N : Net}

abbrev TagId (N : Net) (s : Spec) (n T : ℕ) (c : Fin (n+1)) (l : Fin (T+1-s.y)) (z : Bool) :
    (tagged N s n T).Id := Sum.inr ((c,l),z)

namespace Aligned
variable (a : Aligned s n T N)
include a

theorem is_marker (i : (tagged N s n T).Id × Bool) (h : 6 ≤ slot (tagged N s n T) i % 10) :
    ∃ c l z, i.1 = TagId N s n T c l z ∧
      slot (tagged N s n T) i=10*(c.val+1)+bit z+(if i.2 then 2 else 0) ∧
      day (tagged N s n T) i=l.val+(if i.2 then s.y else 0) := by
  rcases i with ⟨i|⟨⟨c,l⟩,z⟩,b⟩
  · change 6 ≤ (if b then (N.job i).j else (N.job i).i)%10 at h
    rcases a.street i with ⟨x,_,_,f,g⟩|⟨x,_,_,f,g⟩ <;> split at h <;> omega
  refine ⟨c,l,z,rfl,?_,?_⟩
  · cases b
    · rfl
    change 6 ≤ (10*(c.val+1)+old (mode N s) (c.val+1) (l.val+s.y) z)%10 at h
    change 10*(c.val+1)+old (mode N s) (c.val+1) (l.val+s.y) z=10*(c.val+1)+bit z+2
    have e := old_range (mode N s) (c.val+1) (l.val+s.y) z
    cases z <;> simp only [bit,Bool.false_eq_true,↓reduceIte] at * <;> omega
  cases b <;> rfl

theorem pair_codes {i j : (tagged N s n T).Id × Bool}
    (e : day (tagged N s n T) i = day (tagged N s n T) j)
    (h : slot (tagged N s n T) i+1=slot (tagged N s n T) j)
    (g : slot (tagged N s n T) i%10=6 ∨ slot (tagged N s n T) i%10=8) :
    (tagged N s n T).num.code i.1 < (tagged N s n T).num.code j.1 := by
  obtain ⟨c,l,b,x,r,d⟩ := a.is_marker i (by omega)
  obtain ⟨k,m,w,y,q,t⟩ := a.is_marker j (by omega)
  have z : c.val=k.val ∧ l.val=m.val ∧ b=false ∧ w=true := by
    unfold bit at r q
    generalize vi : i.2 = bi at r d
    generalize vj : j.2 = bj at q t
    cases b <;> cases w <;> cases bi <;> cases bj <;> simp at r d q t ⊢ <;> omega
  obtain ⟨v,f,rfl,rfl⟩ := z
  have a1 : c=k := Fin.ext v
  have a2 : l=m := Fin.ext f
  subst k m
  rw [x,y]
  change N.count+(2*(Number.duo (n+1) (T+1-s.y)).code (c,l)+0) <
    N.count+(2*(Number.duo (n+1) (T+1-s.y)).code (c,l)+1)
  omega

theorem ordered (i j : (tagged N s n T).Id × Bool)
    (e : day (tagged N s n T) i = day (tagged N s n T) j)
    (h : place (tagged N s n T) (width n) i < place (tagged N s n T) (width n) j) :
    localOrder N (tagged N s n T) T (day (tagged N s n T) i) i.1 <
      localOrder N (tagged N s n T) T (day (tagged N s n T) i) j.1 := by
  obtain ⟨l,b⟩ := place_cmp e h
  obtain ⟨p,q,d⟩ := a.codes i
  obtain ⟨r,t,f⟩ := a.codes j
  rw [← e] at r t
  rw [local_cmp,p,q,r,t]
  rcases compress_lex s.hy l T (day (tagged N s n T) i) with u|⟨w,x|⟨z,y⟩⟩
  · exact Or.inl u
  · exact Or.inr ⟨w,Or.inl x⟩
  refine Or.inr ⟨w,Or.inr ⟨z,?_⟩⟩
  rcases y with h|⟨v,g⟩
  · apply b h
    rw [h] at d
    exact Bool.eq_iff_iff.mpr (d.trans f.symm)
  exact a.pair_codes e v g

theorem geometry :
    ∃ P, Drawing (tagged N s n T) s (width n) T P :=
  draw (cover_good a.good) a.slices a.ordered

end Aligned

theorem geometry (s : Spec) {n : ℕ} (A : Tests n) :
    ∃ P, Drawing (net s A) s (width n) (length s A) P :=
  Aligned.geometry (N:=base s A)
    ⟨(base_block s A).street,(base_block s A).good,(base_calm s A).sync⟩

end Twin.Calendar
