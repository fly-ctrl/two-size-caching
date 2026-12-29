import Twin.Intervals

namespace Twin.Calendar
open Net Finset
variable {n T : ℕ} {N : Net} {s : Spec}

theorem Aligned.distant (a : Aligned s n T N) (b : s.y+s.y ≤ T) (early : Early s N T) :
    ((tagged N s n T).splitLine (width n)).Distant (2*n*s.b) := by
  classical
  intro i
  obtain ⟨c,q⟩ := a.sandwich b early i
  choose t w h using q
  let K := tagged N s n T
  let f := fun j : Fin n × Bool => TagId N s n T (outer c j.1) (t j) j.2
  have g : Function.Injective f := by
    rintro ⟨j,x⟩ ⟨k,y⟩ e
    have p : ((outer c j,t (j,x)),x) = ((outer c k,t (k,y)),y) := Sum.inr.inj e
    exact Prod.ext ((omitOne c) (congrArg (fun z => z.1.1) p)) (Prod.mk.inj p).2
  refine ⟨univ.image f,?_,?_⟩
  · rw [sum_image g.injOn]
    change 2*n*s.b ≤ ∑ _j : Fin n × Bool, s.b
    simp [Nat.mul_comm]
  intro j hj
  obtain ⟨k,_,rfl⟩ := mem_image.mp hj
  have p : place K (width n) (i,false) < place K (width n) (f k,w k) ∧
      place K (width n) (f k,w k) < place K (width n) (i,true) := h k
  refine ⟨?_,w k,p⟩
  intro e
  rw [e] at p
  cases u : w k <;> rw [u] at p <;> omega

theorem distant (s : Spec) (A : Tests n) :
    (path s A).Distant (2*n*s.b) ∧ (wire s A).Distant (2*n*s.b) := by
  have a : Aligned s n (length s A) (base s A) :=
    ⟨(base_block s A).street,(base_block s A).good,(base_calm s A).sync⟩
  have b : s.y+s.y ≤ length s A := by unfold length; have := pause_len s; omega
  have h := a.distant b (base_calm s A).endby
  refine ⟨h,?_⟩
  rw [wire,(net_good s A).emit_eq]
  exact (word s A).as_list _ h

end Twin.Calendar
