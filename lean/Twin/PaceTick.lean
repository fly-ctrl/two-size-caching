import Twin.PaceSchedule

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace RAM

namespace Scan
variable {A : Scheme} {n t i j : ℕ}
theorem stamp (h : n<period A) (t : ℕ) :
    time A (start A t+n)=t ∧ phase A (start A t+n)=n := by
  rw [start,Nat.add_comm]
  exact ⟨tail_push h _,head_push h _⟩

theorem division (n : ℕ) : start A (time A n)+phase A n=n := Nat.div_add_mod _ _

theorem on (h : start A t≤n) (b : n<start A (t+1)) : time A n=t := by
  rw [begins] at b
  have v : n-start A t<period A := by omega
  simpa only [Nat.add_sub_of_le h] using (stamp v t).1

theorem atPhase (h : start A t≤n) (b : n<start A (t+1)) : start A t+phase A n=n := by
  have e := division (A:=A) n
  rwa [on h b] at e

theorem order (h : t≤A.steps) :
    start A (t+1)≤(machine A).turns := Nat.mul_le_mul_left _ (Nat.succ_le_succ h)

theorem date (l : 0<A.lanes) (h : n<(machine A).turns) :
    time A n≤A.steps := by
  apply Nat.le_of_lt_succ
  rw [time,Nat.div_lt_iff_lt_mul (pos _ l),Nat.mul_comm]
  exact h

theorem inside (l : 0<A.lanes) (n : ℕ) :
    start A (time A n)≤n ∧ n<start A (time A n+1) := by
  have a := division (A:=A) n
  have b : phase A n<period A := Nat.mod_lt _ (pos _ l)
  rw [begins]
  omega

theorem indices (l : 0<A.lanes) (n : ℕ) :
    row A n<A.lanes ∧ col A n<A.lanes := by
  have h : phase A n < A.lanes+(square A + square A) := Nat.mod_lt _ (pos _ l)
  have e : 0<square A := Nat.mul_pos l l
  have g : pair A n < square A := by
    unfold pair
    split <;> unfold earlier offset at * <;> omega
  exact ⟨(Nat.div_lt_iff_lt_mul l).mpr g,Nat.mod_lt _ l⟩

theorem locations (l : 0<A.lanes) (n : ℕ) :
    address A n < (machine A).words ∧ lookup A n < (machine A).words := by
  obtain ⟨u,v⟩ := indices l n
  have e : address A n<(machine A).words := by
    apply bank_lt
    split
    · assumption
    exact v
  refine ⟨e,?_⟩
  unfold lookup
  split
  · exact e
  exact bank_lt _ _ u

theorem issue (t : ℕ) (h : i<A.lanes) :
    time A (start A t+i)=t ∧ phase A (start A t+i)=i ∧
    address A (start A t+i)=bank A t i := by
  obtain ⟨u,v⟩ := stamp (show i<period A by unfold period;omega) t
  exact ⟨u,v,by rw [address,u,v,if_pos h]⟩
end Scan

end RAM

end
end Twin.Pace
