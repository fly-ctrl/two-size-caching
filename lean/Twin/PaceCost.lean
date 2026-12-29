import Twin.PaceBill

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace RAM

namespace Code
variable (p : Code) (x : Data)

def arguments (r : Reg) (a : Memory) (t : ℕ) : Call :=
  let i := (p.device x).addr t (r t)
  let j := (p.device x).peer t (r t)
  ⟨t,r t,a t i,a t j,r (t+1),a (t+1) i⟩

def cost (r : Reg) (a : Memory) :=
  p.setup x + ∑ i ∈ range (p.device x).turns, (p.invoke x (p.arguments x r a i)+1)

variable {p x} {r : Reg} {a : Memory}
theorem within (e : (p.device x).Run r a) (t : ℕ) (h : t<(p.device x).turns) :
    p.valid x (p.arguments x r a t) := by
  have k := e.live _ h
  have v := e.sane _ h.le
  have w := e.sane _ h
  exact ⟨h,v.1,v.2 _ k.1,v.2 _ k.2.1,w.1,w.2 _ k.1⟩

def Budgeted (p : Code) (x : Data) (r : Reg) (a : Memory) (d : ℕ) :=
  p.cost x r a≤horizon x (2*(d+1)) ∧
  ∀ t, t≤(p.device x).turns →
    t<2^width x d ∧ r t<2^width x d ∧ ∀ i, i<(p.device x).words →
      i<2^width x d ∧ a t i<2^width x d

theorem scope {d : ℕ} (v : p.bounded x d) (e : (p.device x).Run r a) :
    Budgeted p x r a d := by
  obtain ⟨u,z,l,w,g⟩ := v
  constructor
  · have b : (∑ i ∈ range (p.device x).turns, (p.invoke x (p.arguments x r a i)+1))
        ≤ (p.device x).turns * (horizon x d+1) := by
      have h : ∀ i ∈ range (p.device x).turns,
          p.invoke x (p.arguments x r a i)+1≤horizon x d+1 :=
        fun i e' => Nat.succ_le_succ (g _ (within e i (mem_range.mp e')))
      simpa only [sum_const,card_range,smul_eq_mul] using sum_le_sum h
    have c := all_steps (x:=x) (y:=List.replicate (p.device x).turns true)
      (d:=d) (by rw [List.length_replicate];exact w)
    rw [List.length_replicate,Nat.succ_mul] at c
    unfold cost
    omega
  intro t h
  obtain ⟨i,k⟩ := e.sane _ h
  have m := bits x d
  exact ⟨(h.trans w).trans_lt m,(i.trans_le l).trans m,
    fun j b => ⟨(b.trans_le z).trans m,((k j b).trans_le l).trans m⟩⟩
end Code

end RAM

end
end Twin.Pace
