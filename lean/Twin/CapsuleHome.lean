import Twin.CapsuleSlot

namespace Twin.Capsule
open Finset Row

namespace Mix
variable {n C k : ℕ} {s : Spec} {M : Finset (Fin n)} {V F : Row n}
    (t : ℕ)

def whereAt (s : Spec) (M : Finset (Fin n)) (V F : Row n) (r : Fin n) (t) :
    (net s M t).Id → ℕ :=
  Sum.elim (Sum.elim (Copy.location (first s M t) (V-F) V)
    (Copy.location (last s M t) V V)) (fun _ => slot s V r)

theorem Debit.homes (h : Debit s M V F k) (b : banded s C V) {r : Fin n}
    (c : F r=s.a) :
    Stored (board s M t) C (pick s M V F t) (whereAt s M V F r t) := by
  have e (v) : (V-F) v ≤ V v := Nat.sub_le _ _
  have f := h.first b t
  have l := last_supply b M t
  have q := f.seated e b (size_first _ _ _)
  have g := l.seated (V:=V) (fun _ => le_rfl) b (size_last _ _ _)
  have m : r∈M := ((h.legal r).resolve_left (by rw [c];exact s.ha.ne')).1
  have w := slot_inside s b r
  refine (q.add g ?_).add (stored_back s b r t) ?_
  · intro i j _ _
    by_cases y : i.1=j.1
    · right;left
      exact .inr ⟨congrArg (mid s M t) y,le_of_eq (congrArg (fun v : Fin n => v.val+1) y)⟩
    exact .inl ((f.window e i).apart (l.window (V:=V) (fun _ => le_rfl) j) y)
  rintro (i|i) j _ _
  · by_cases y : i.1=r
    · left;left
      refine (f.range V i).2.trans ?_
      change _≤slot s V r
      rw [Pi.sub_apply,y,c,slot,pre_step]
      have := h.le b r
      omega
    exact .inl ((f.window e i).apart w y)
  by_cases y : i.1=r
  · right;right
    exact .inr ⟨show t+s.x=mid s M t i.1 by simp [y,mid,m],Nat.zero_le _⟩
  exact .inl ((l.window (V:=V) (fun _ => le_rfl) i).apart w y)

theorem Debit.plan (h : Debit s M V F k) (b : banded s C V) :
    (block s M).Plan C V V k := by
  obtain ⟨r,c⟩ := h.used
  intro u
  refine ⟨pick s M V F u,whereAt s M V F r u,
    ⟨h.homes u b c,?_,?_⟩, h.value u b⟩
  · rintro ((i|i)|i) _ a
    · exact ((h.first b u).window (V:=V) (fun v => Nat.sub_le (V v) (F v)) i).2
    · exact ((interior s M u i.1).1.ne' a).elim
    exact (slot_inside s b r).2.trans (increasing _ (Nat.succ_le_succ r.isLt.le))
  rintro ((i|i)|i) _ a
  · change mid s M u i.1=u+(s.x+s.y) at a
    rw [← add_assoc] at a
    exact ((interior s M u i.1).2.ne a).elim
  · exact ((last_supply b M u).window (V:=V) (fun _ => le_rfl) i).1
  change u+s.x=u+(s.x+s.y) at a
  have := s.hy
  omega
end Mix

end Twin.Capsule

