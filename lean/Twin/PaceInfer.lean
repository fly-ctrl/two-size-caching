import Twin.PaceLedger

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace Slab
open Classical
variable {A : Slab}

def names (a : Table) : Tray := fun t i => (a t i).name

namespace Rules
variable {a : Table} (r : A.Rules a)
include r
theorem legal : A.legal := (r.single _ (Nat.zero_le _) _ (Nat.zero_le _)).1

theorem basic : A.Basic (names a) := by
  refine ⟨fun t ht i hi => (r.single t ht i hi).2.1,?_,?_⟩
  · intro t ht i hi j hj u e
    by_contra d
    exact (r.two t ht i hi j hj d).1 u e
  intro t ht i hi
  exact (r.move _ ht _ hi _ hi).1 rfl

theorem eqs (t : ℕ) (h : t≤A.T+1) (i : ℕ) (l : i≤A.c) :
    (a t i).used=A.usage (names a) t i ∧
    (a t i).total=(a t 0).total + A.gain (names a) t i := by
  induction i with
  | zero =>
    simp only [usage,gain,range_zero,sum_empty,add_zero,and_true]
    exact (r.single t h 0 l).2.2.1 rfl
  | succ i ih =>
    have v : i≤A.c := by omega
    have k := ih v
    obtain ⟨b,c⟩ := (r.two t h i v _ l (by omega)).2 rfl
    rw [b,c,k.1,k.2,usage_step,gain_step,add_assoc (a t 0).total]
    exact ⟨rfl,rfl⟩

theorem income (g : A.Geometry) {p : A.Pick} (u : A.Register (names a) p)
    (t : ℕ) (h : t≤A.T+1) : (a t 0).total=g.past p t := by
  induction t with
  | zero =>
    rw [g.past_zero]
    exact (r.single _ h _ (Nat.zero_le _)).2.2.2.1 rfl rfl
  | succ t ih =>
    have v : t≤A.T+1 := by omega
    have w := (r.move t h _ le_rfl 0 (Nat.zero_le _)).2 rfl rfl
    rw [w,(r.eqs t v _ le_rfl).2,ih v,g.past_step u t v]

theorem restore (g : A.Geometry) : A.yes := by
  obtain ⟨p,u⟩ := r.basic.recover g
  refine ⟨r.legal,p,?_,(u.bounded g).mpr ?_⟩
  · have h := Nat.le_succ A.T
    have w := (r.single _ h 0 (Nat.zero_le _)).2.2.2.2.2 rfl rfl
    rwa [r.income g u _ h,g.past_full] at w
  intro t ht
  rw [← (r.eqs _ ht _ le_rfl).1]
  exact (r.single _ ht _ le_rfl).2.2.2.2.1 rfl
end Rules

theorem iff_system (h : A.legal → Nonempty A.Geometry) : A.yes ↔ A.system.yes := by
  constructor
  · intro e
    exact (h e.1).some.build e
  intro b
  obtain ⟨a,r⟩ := A.unpack b
  exact r.restore (h r.legal).some

end Slab

end
end Twin.Pace

