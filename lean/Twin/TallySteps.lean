import Twin.TallyParts

namespace Twin.Tally
open Finset Capsule Line Amount
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v h r q W z t : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {a b : Sheet}

theorem attach_yes (e : Exact P s a.line C a.price a.units) (h : P) (t : Stock b s C r) :
    Stock (a.join b) s C r := by
  have q := zeroStock e h
  have h' : reserve a s C 0 0 :=
    q.yes 0 le_rfl (Nat.mul_pos s.hca s.hcb) .zero
  rw [← zero_add r]
  apply link q t
  intro i l d g
  rw [zero_add] at l
  have f := append_at q t h' (j:=i) (t.yes i l d g)
  rwa [zero_add i] at f

theorem attach_no (e : Exact P s a.line C a.price a.units)
    (m : 4*(s.ca*s.cb)≤a.price) (h : ¬P) (t : Stock b s C r) :
    Stock (a.join b) s C (r+1) := by
  have q := oneStock e m h
  rw [add_comm]
  apply link q t
  intro d f l g
  obtain ⟨i,j,rfl,hj,u,w⟩ := Blow.pop g (r:=r) (by omega)
  exact append_at q t (high e m (by omega) u) (j:=j) (t.yes j hj (by omega) w)

def blank (s : Spec) : Sheet :=
  ⟨Fin 0,inferInstance,stubs s.a 0,0,fullAmounts s.a 0⟩

theorem empty_stock (h : s.b≤C) : Stock (blank s) s C 0 := by
  have e := stub_cert (.inl rfl : s.size s.a) h 0
  rw [mul_zero] at e
  have u : Cert (blank s).line s C (blank s).price (blank s).units := e
  refine ⟨u,⟨0,0,by simp [blank]⟩,by simp,?_,?_⟩
  · intro p _
    have a : (blank s).line.value s p=0 := by
      change (stubs s.a 0).value s p=0
      change Fin 0 → Bool at p
      simp [Line.value]
    rw [a]
    exact ⟨Nat.zero_le _,by change Blow s (0-Gap.least s*0-0);simp; exact .zero⟩
  intro d f _ _
  exact ⟨0,by simp [Nat.eq_zero_of_le_zero f,Sheet.whole,blank],bypass u.word h⟩

end
end Twin.Tally

