import Twin.PolyCTransduce

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

open TM
variable {M : Machine} {v w x : Config}

theorem one_choice (a : Deterministic M) (b : real M v w) (c : real M v x) : w=x := by
  obtain ⟨p,d,h,e,f⟩ := b
  obtain ⟨u,l,y,g,k⟩ := c
  obtain ⟨_,_,q,r,s⟩ := Rule.mk.inj (a _ h _ y rfl rfl)
  subst d p
  exact config_eq q (e.trans g.symm) (fun i => (f i).trans (k i).symm)

theorem unique_end (a : Deterministic M) {i j : ℕ} (e : ∀ u, ¬real M w u)
    (f : ∀ u, ¬real M x u) (h : Walk M v w i) (g : Walk M v x j) : w=x ∧ i=j := by
  induction h generalizing j with
  | nil =>
    cases g with
    | nil => exact ⟨rfl,rfl⟩
    | cons y _ => exact (e _ y).elim
  | cons y _ ih =>
    cases g with
    | nil => exact (f _ y).elim
    | cons u v =>
      obtain ⟨d,t⟩ := ih (j:=_) e (by rw [one_choice a y u]; exact v)
      exact ⟨d,congrArg Nat.succ t⟩

def StrictTime (A : Language) :=
  ∃ (M : Machine) (d : ℕ), ∀ a, A a ↔
    ∃ (c : Config) (i : ℕ), i≤(a.length+2)^d ∧ Walk M (M.first a) c i ∧ c.state∈M.final

theorem strict (A : Language) : NP A ↔ StrictTime A := by
  unfold NP StrictTime
  apply exists_congr
  intro m
  apply exists_congr
  intro d
  apply forall_congr'
  intro b
  rw [Counter.accepts_iff]
  apply iff_congr Iff.rfl
  apply exists_congr
  intro e
  constructor
  · rintro ⟨⟨i,h,g⟩,f⟩
    exact ⟨i,h,g,f⟩
  rintro ⟨i,h,g,f⟩
  exact ⟨⟨i,h,g⟩,f⟩

theorem full (s : Spec) :
    NPComplete (flow s) ∧ NPComplete (caching s false) ∧ NPComplete (caching s true) :=
  ⟨np_complete s .path,np_complete s (.cache false),np_complete s (.cache true)⟩

theorem one_two (u v : ℕ) (hu : 0<u) (hv : 0<v) :
    let s := Reduction.oneTwo u v hu hv
    NPComplete (flow s) ∧ NPComplete (caching s false) ∧ NPComplete (caching s true) :=
  full _

end Counter

end
end Twin.Poly
