import Twin.CollarExpense

namespace Twin.Collar
open Finset Direct

variable {I : Type} [Fintype I] {L : Line I} {s : Spec} {k C : ℕ} {p : I → Bool}
  {d : I → Clock.Slot k}

def expand (s : Spec) (d : I → Clock.Slot k) : Obj I → ℕ :=
  Sum.elim (fun i => (d i).val*s.a) (fun _ => 0)

theorem split_slots {u v : Clock.Slot k} (s : Spec) (e : u≠v) :
    Apart (u.val*s.a) s.a (v.val*s.a) s.a := by
  rcases lt_or_gt_of_ne e with h|h
  · left
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ h
  right
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ h

theorem apply_check (a : Page L) (w : C/s.a=k+2) (g : s.b≤C)
    (h : Direct.check L p d) : Valid (wrap s L) (choose p) (expand s d) C := by
  constructor
  · rintro (i|j)
    · exact ⟨dvd_mul_left _ _,limit (w.symm ▸ (d i).isLt)⟩
    exact ⟨dvd_zero _,by simpa [expand,wrap] using g⟩
  rintro (i|j) e
  · rintro (r|u) b f z
    · exact split_slots s (h i e r b (Nat.lt_of_add_lt_add_left f) (Nat.lt_of_add_lt_add_left z))
    obtain ⟨l,_⟩ := inner a i false
    obtain ⟨_,v⟩ := inner a i true
    change tick L (.inl i,false)<tick L (.inr u,b) at f
    change tick L (.inr u,b)<tick L (.inl i,true) at z
    cases b
    · change tick L (.inl i,false)<0+u.val at f
      omega
    change 3*Fintype.card I+u.val<tick L (.inl i,true) at z
    omega
  exact Bool.false_ne_true e |>.elim

end Twin.Collar
