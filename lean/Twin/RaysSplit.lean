import Twin.RaysCharge

namespace Twin.Rays
open Finset Capsule Row

variable {s : Spec} {A B : Net} {l u v w C D : ℕ}

-- Explicit projection lemmas keep this independent branch self-contained.
theorem netGain (N : Net) (s : Spec) (p : N.Pick) :
    N.gain s p=N.eval p (fun e => s.fee e.d) := rfl

theorem leftEndpoint {I} (L : Line I) (i) : L.l i=L.atTime (i,false) := rfl
theorem rightEndpoint {I} (L : Line I) (i) : L.r i=L.atTime (i,true) := rfl

theorem divide (a : A.Good s w l u) (b : B.Good s w u v) (i : l<u) (j : u<v)
    {p : (A.plus B).Pick} (h : Charge s (A.plus B) p C l v D) :
    ∃ d e, d+e=D ∧ Charge s A (p ∘ Sum.inl) C l u d ∧
      Charge s B (p ∘ Sum.inr) C u v e ∧ ∀ r,
      B.starts (p ∘ Sum.inr) u r ≤ A.stops (p ∘ Sum.inl) u r +
          (C-A.level (p ∘ Sum.inl) (u-1)) := by
  have x : ∀ t,l≤t → t<u → A.level (p ∘ Sum.inl) t ≤ C := by
    intro t f g
    simpa only [Net.level_plus,b.off _ _ (.inl g),add_zero] using h.hold t f (g.trans j)
  have y : ∀ t,u≤t → t<v → B.level (p ∘ Sum.inr) t ≤ C := by
    intro t f g
    simpa only [Net.level_plus,a.off _ _ (.inr f),zero_add] using h.hold t (by omega) g
  obtain ⟨d,m⟩ := bill a x
  obtain ⟨e,n⟩ := bill b y
  refine ⟨d,e,?_,⟨x,?_,m⟩,⟨y,?_,n⟩,?_⟩
  · have z := h.price
    rw [netGain,Net.eval_plus,Nat.mul_add,
      show v-l=(u-l)+(v-u) by omega,add_mul] at z
    unfold Net.gain at m n
    omega
  · intro t f g r
    simpa only [Net.level_plus, Net.starts_plus, Net.stops_plus,
        b.off _ (t-1) (.inl (by omega)), b.noStart _ _ r (.inl g),
        b.noStop _ _ r (.inl g.le),add_zero] using h.account t f (g.trans j) r
  · intro t f g r
    simpa only [Net.level_plus, Net.starts_plus, Net.stops_plus,
        a.off _ (t-1) (.inr (by omega)), a.noStart _ _ r (.inr f.le),
        a.noStop _ _ r (.inr f),zero_add] using h.account t (i.trans f) g r
  · intro r
    have o := h.account u i j r
    simp only [Net.level_plus, Net.starts_plus, Net.stops_plus,
      b.off _ (u-1) (.inl (by omega)),a.noStart _ u r (.inr le_rfl),
      b.noStop _ u r (.inl le_rfl),add_zero,zero_add] at o
    omega

def Walk {n : ℕ} {s} (A : Block s n) (C : ℕ) (V U : Row n) (e f D : ℕ) :=
  ∃ t p, Charge s (A.out t).N p C t (t+A.duration) D ∧
    (∀ r,(A.out t).N.starts p t r≤pre V r+e) ∧
    (∀ r,(A.out t).N.stops p (t+A.duration) r=pre U r) ∧
    f=C-(A.out t).N.level p (t+A.duration-1)

section
variable {n e f : ℕ} {P Q : Block s n} {V U : Row n}

theorem Walk.split (q : Walk (P.seq Q) C V U e f D) :
    ∃ W g d k, d+k=D ∧ Walk P C V W e g d ∧ Walk Q C W U g f k := by
  obtain ⟨t,p,z,h,m,j⟩ := q
  simp only [Block.seq,Board.plus,← add_assoc] at p z h m j
  obtain ⟨d,k,l,a,b,r⟩ := divide (P.good t) (Q.good _) (P.moves t) (Q.moves _) z
  obtain ⟨W,x⟩ := P.close t (p ∘ Sum.inl)
  refine ⟨W,_,d,k,l,⟨_,_,a,?_,x,rfl⟩,_,_,b,?_,?_,?_⟩
  · intro i
    simpa only [Net.starts_plus,(Q.good _).noStart _ _ i (.inl (P.moves t)),add_zero] using h i
  · intro i
    rw [← x]
    exact r i
  · intro i
    simpa only [Net.stops_plus,(P.good t).noStop _ _ i (.inr (Q.moves _)),zero_add] using m i
  have := Q.positive
  simpa only [Net.level_plus,(P.good t).off _ (t+P.duration+Q.duration-1)
    (.inr (by omega)),zero_add] using j

theorem Walk.packed (q : Walk P C V U 0 f 0) : P.Run C V U ∧ f=0 := by
  obtain ⟨t,p,h,l,r,g⟩ := q
  have b := h.tight (P.good t)
  refine ⟨⟨t,p,b,fun i => (l i).trans_eq (add_zero _),r⟩,?_⟩
  have := P.positive
  rw [g,b.full _ (by omega) (by omega),Nat.sub_self]

end

end Twin.Rays
