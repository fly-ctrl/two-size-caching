import Twin.Residence

namespace Twin
variable {I J : Type} [Fintype I] [Fintype J]
variable {s : Spec} {C B Z : ℕ} {f : Bool}

theorem Input.Same.static {W : Input I} {U : Input J} {p : I ≃ J} (a : W.Same U p)
    (b : W.Static s f C B) : U.Static s f C B := by
  obtain ⟨x,d,r,h,e⟩ := b
  obtain ⟨y,v,c,u⟩ := a.lift_bill s r
  let addr := fun j => d (p.symm j)
  have ad (i) : addr (p i) = d i := by simp [addr]
  have orig (t : Fin U.len) (i : I) (g : U.needs f y t (p i)) :
      W.needs f x (t.cast a.length.symm) i := by
    rw [needs,a.atSlot (t.cast a.length.symm) t rfl,p.injective.eq_iff,u] at g
    exact g
  refine ⟨y,addr,v,⟨?_,?_⟩,c.le.trans e⟩
  · intro t i b
    obtain ⟨j,rfl⟩ := p.surjective i
    rw [ad,a.sizes]
    exact h.1 _ _ (orig t j b)
  · intro t i j n q g
    obtain ⟨l,rfl⟩ := p.surjective i
    obtain ⟨m,rfl⟩ := p.surjective j
    rw [ad,ad,a.sizes,a.sizes]
    exact h.2 _ _ _ (fun z => n (congrArg p z)) (orig t l q) (orig t m g)

def Wire.Static (w : Wire) (s : Spec) (f : Bool) (C B : ℕ) :=
  ∃ b : w.Ok, (w.input b).Static s f C B

theorem Wire.Static.weak {w : Wire} (g : w.Static s f C B) : w.CacheYes s f C B := by
  obtain ⟨b,x⟩ := g
  exact ⟨b,Input.weak _ x⟩

theorem Wire.as_list {W : Input I} (c : Number I) (g : W.Static s f C B) :
    (encode W c).Static s f C B :=
  ⟨encode_ok W c,(same W c _).static g⟩

open Line
theorem Band.Static.cache {L : Line I} (h : Band.Static L s C Z)
    (a : L.Word s) (c : Number I) (dvd : ∀ u, s.size u → u ∣ C) :
    let W := Wire.encode a.input c
    W.Static s false C (L.budget s Z) ∧
    (W.expand s).Static s true (C+s.b)
      ((L.pad s).budget s (Z+guardValue I s)) := by
  obtain ⟨p,d,q,r,t⟩ := h
  dsimp only
  rw [Wire.expand_eq _ a]
  constructor
  · apply Wire.as_list
    have x := a.inject ((a.optional_iff _).mpr q)
    refine ⟨_,_,x,r.optional a,?_⟩
    have b := a.bill x
    rw [a.hits_retain] at b
    unfold budget
    omega
  · apply Wire.as_list
    have x := a.expanded.inject ((a.forced_iff (Gap.put p)).mpr q)
    refine ⟨_,_,x,r.guarded a dvd,?_⟩
    have b := a.expanded.bill x
    rw [a.expanded.hits_retain,Gap.paid] at b
    unfold budget
    omega

namespace Band
open Series

variable {n : ℕ} (s : Spec) (F : ℕ → Graph n) (k r : ℕ)

def Complete (P : Prop) :=
  let W := output s F k r
  (P ↔ Static (route s F k r) s (k*s.L) (score s F k r)) ∧
  (P ↔ W.Static s false (k*s.L) (cheap s F k r)) ∧
  (P ↔ (W.expand s).Static s true (k*s.L+s.b) (full s F k r))

theorem all_three {P : Prop} (hn : 0 < n) (hr : 0 < r) (a : P ↔ Has s F k r) :
    Complete s F k r P := by
  have b := a.trans (aligned s F k r hr)
  obtain ⟨_,_,p,q⟩ := lists s F k r hn hr
  have forward (j : P) :
      let W := output s F k r
      W.Static s false (k*s.L) (cheap s F k r) ∧
      (W.expand s).Static s true (k*s.L+s.b) (full s F k r) := by
    dsimp only
    unfold output
    rw [(valid s F k r).emit_eq]
    apply (b.mp j).cache
    intro u h
    apply dvd_mul_of_dvd_right
    rcases h with e|e
    · rw [e]; exact Nat.dvd_lcm_left _ _
    rw [e]; exact Nat.dvd_lcm_right _ _
  exact ⟨b,⟨fun j => (forward j).1,fun t => (a.trans p).mpr t.weak⟩,
    ⟨fun j => (forward j).2,fun t => (a.trans q).mpr t.weak⟩⟩

theorem independent (G : Graph n) (hn : 0 < n) :
    Complete s (fun _ => G) k 1 (G.Independent k) :=
  all_three s _ _ _ hn (by decide) (Wrap.singleton s k G)

theorem chained {v : ℕ} (C : Chain k v) (hv : 0 < v) (hk : 0 < k) (hr : 0 < r) :
    Complete s (C.small s r) (4*k) r (C.Clique r) :=
  all_three s _ _ _ (by omega) hr (C.compact_iff s r hk hr)

end Band
end Twin
