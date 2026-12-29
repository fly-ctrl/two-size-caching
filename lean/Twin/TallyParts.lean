import Twin.TallyJoin

namespace Twin.Tally
open Finset Capsule Line Amount
noncomputable section

variable {s : Spec} {X Y Z C T n i j d u v h r q W z t : ℕ}
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {M : Line J}
variable {p : I → Bool} {P : Prop} {x : I → ℝ} {y : J → ℝ}
variable {a b : Sheet}

theorem zeroStock (e : Exact P s a.line C a.price a.units) (h : P) :
    Stock a s C 0 := by
  refine ⟨e.optimal,e.fee,by simp,?_,?_⟩
  · intro p g
    have j := (e.no p g).1
    simpa only [Sheet.whole,mul_zero,Nat.sub_zero] using
      (show a.line.value s p≤a.price ∧ Blow s (a.price-a.line.value s p) from
        ⟨j.1,Blow.prior j.2.2⟩)
  intro d f _ _
  exact ⟨a.price,by simp [Nat.eq_zero_of_le_zero f,Sheet.whole],e.yes _ ((apex e.fee P).mpr h)⟩

theorem high (e : Exact P s a.line C a.price a.units)
    (m : 4*(s.ca*s.cb)≤a.price) (h : i<s.ca*s.cb) (d : step s i) :
    reserve a s C 1 i := by
  have p := (Gap.minimum s).1
  have v := (listed.mp (least_list s)).2.1
  have y := Gap.multiple d
  have f := fullFee (Nat.dvd_sub (feeMultiple e.fee) y)
    (show s.ca*s.cb≤a.price-(Gap.least s+i) by omega)
  refine ⟨a.price-(Gap.least s+i),by simp only [Sheet.whole,mul_one];omega,e.yes _ ?_⟩
  refine ⟨⟨by omega,f,?_⟩,fun _ => (by omega : False).elim⟩
  rw [show a.price-(a.price-(Gap.least s+i))=Gap.least s+i by omega]
  exact d

theorem oneStock (e : Exact P s a.line C a.price a.units)
    (m : 4*(s.ca*s.cb)≤a.price) (h : ¬P) : Stock a s C 1 := by
  have v := (listed.mp (least_list s)).2.1
  refine ⟨e.optimal,e.fee,by rw [mul_one];omega,?_,?_⟩
  · intro p g
    obtain ⟨⟨l,_,f⟩,q⟩ := e.no p g
    have := mt q h
    have w := Gap.minimal (by omega : 0<a.price-a.line.value s p) f
    simp only [Sheet.whole,mul_one]
    refine ⟨by omega,Blow.next ?_⟩
    unfold step
    rwa [show Gap.least s+(a.price-Gap.least s-a.line.value s p)=
      a.price-a.line.value s p by omega]
  intro d f g l
  obtain ⟨i,j,r,w,c,_⟩ := Blow.pop l (r:=0) f
  rw [show d=i by omega]
  exact high e m (by omega) c

end
end Twin.Tally
