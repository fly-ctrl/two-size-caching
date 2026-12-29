import Twin.CapsuleMixRead

namespace Twin.Capsule
open Finset Row

namespace Mix
variable {s : Spec} {n : ℕ} {V U : Row n} {i j : Fin n}

def stays (s : Spec) (V U : Row n) (i : Fin n) :=
  V i = 2*s.L ∧ pre U (i.val+1)=pre V (i.val+1)

theorem jump {Z : Row n} (p : stays s V U i)
    (m : ∀ r,pre Z r≤pre V r ∧ pre U r≤pre Z r+s.a)
    (w : Z i+s.a≤2*s.L) :
    pre V i.val=pre Z i.val ∧ pre V (i.val+1)=pre Z (i.val+1)+s.a := by
  obtain ⟨a,b⟩ := p
  have := m (i.val+1)
  have := m i.val
  rw [pre_step] at b
  simp only [pre_step] at *
  omega

theorem conflict (lt : i<j) (g : Step s {i,j} V U)
    (a : stays s V U i) (b : stays s V U j) : False := by
  obtain ⟨Z,m,h,d⟩ := g.local_data
  have hi := (jump a m (h i (by simp))).2
  have hj := (jump b m (h j (by simp))).1
  have gap (r : ℕ) (l : i.val+1≤r) (w : r≤j.val) :
      pre V r % s.b=(pre Z r + s.a) % s.b := by
    induction r,l using Nat.le_induction with
    | base => rw [hi]
    | succ r l ih =>
      let v : Fin n := ⟨r,by omega⟩
      have hv : v∉({i,j} : Finset (Fin n)) := by
        simp only [mem_insert,mem_singleton]
        have : v.val=r := rfl
        omega
      change pre V (v.val+1) % s.b = (pre Z (v.val+1) + s.a) % s.b
      rw [pre_step,pre_step,add_right_comm (pre Z _),Nat.add_mod,Nat.mod_eq_zero_of_dvd
        (g.high v),add_zero, Nat.mod_mod]
      rw [Nat.add_mod (_+s.a) (Z v),Nat.mod_eq_zero_of_dvd (d v hv),add_zero,Nat.mod_mod]
      exact ih (by omega)
  have k := gap j.val lt le_rfl
  rw [← hj,Nat.mod_eq_zero_of_dvd (pre_dvd g.high _),Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (pre_dvd g.high _),zero_add,Nat.mod_mod,
      Nat.mod_eq_of_lt s.hab] at k
  exact s.ha.ne k
end Mix

end Twin.Capsule

