import Twin.PaceCensus

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace Slab
open Classical
variable {A : Slab}

variable {f : Tray} {p : A.Pick} {t i : ℕ}
theorem usage_step (f : Tray) (t i : ℕ) :
    A.usage f t (i+1)=A.usage f t i+A.extraLoad t (f t i) := by
  rw [usage,usage,sum_range_succ,add_assoc]

theorem gain_step (f : Tray) (t i : ℕ) :
    A.gain f t (i+1)=A.gain f t i+A.earn t (f t i) := by
  rw [gain,gain,sum_range_succ]

theorem usage_le (f : Tray) (t : ℕ) (h : i≤A.c) : A.usage f t i≤A.usage f t A.c :=
  Nat.add_le_add_left (sum_le_sum_of_subset (range_mono h)) _
theorem gain_le (f : Tray) (t : ℕ) (h : i≤A.c) : A.gain f t i≤A.gain f t A.c :=
  sum_le_sum_of_subset (range_mono h)

namespace Geometry
variable (g : A.Geometry)
def fill (p : A.Pick) (f : Tray) : Table :=
  fun t i => ⟨f t i,A.usage f t i,g.past p t + A.gain f t i⟩

include g in
theorem fill_rules (a : A.Register f p) (l : A.legal)
    (m : A.goal ≤ A.value p) (b : A.Fits p) :
    A.Rules (g.fill p f) := by
  refine ⟨?_,?_,?_⟩
  · intro t ht i hi
    refine ⟨l,a.localTest _ ht _ hi,?_,?_,?_,?_⟩
    · rintro rfl
      simp [fill,usage]
    · rintro rfl rfl
      simp [fill,past_zero,gain]
    · rintro rfl
      exact (a.bounded g).mp b t ht
    rintro rfl rfl
    simpa only [past_full,fill,gain,range_zero,sum_empty,add_zero] using m
  · intro t ht i hi j hj e
    refine ⟨fun h g => e (a.unique _ ht _ hi _ hj h g),?_⟩
    rintro rfl
    simp only [fill,usage_step,gain_step,add_assoc,and_self]
  intro t ht i hi j hj
  constructor
  · rintro rfl
    exact a.carry _ ht _ hi
  rintro rfl rfl
  simp only [fill,g.past_step a t ht.le,gain,range_zero,sum_empty,add_zero]

theorem digits (a : A.Register f p) (b : A.Fits p) (ht : t≤A.T+1) (hi : i≤A.c) :
    (g.fill p f t i).name<A.radix ∧ (g.fill p f t i).used<A.radix ∧
      (g.fill p f t i).total<A.radix := by
  have x := (a.localTest _ ht _ hi).1
  have y := (usage_le f t hi).trans ((a.bounded g).mp b t ht)
  have k := g.past_le p (t+1)
  rw [g.past_step a t ht] at k
  have z := (Nat.add_le_add_left (gain_le f t hi) _).trans k
  simp only [fill,radix]
  omega

include g in
theorem build (e : A.yes) : A.system.yes := by
  obtain ⟨l,p,m,b⟩ := e
  obtain ⟨f,a⟩ := register g b
  exact A.encode (g.fill_rules a l m b) fun _ h _ i => g.digits a b h i
end Geometry

end Slab

end
end Twin.Pace

