import Twin.RaysBreak

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Axis
variable {s t : Spec} {n : ℕ} {R S : ℕ → ℕ → Prop} {u v w x y z : ℕ}

variable {I : Type} [Fintype I] {L : Line I} {C U V : ℕ} {P : Prop} {r : Bool}

variable (reg : Region P s L C U V) (d : pays s r) {p : I → Bool} (f : L.Fits p C)

include reg d in
theorem tieLP (t : Spec) (a : s.a=t.a) (b : s.b=t.b) (q : t.x=t.y)
    (g) (h : L.opt s (L.LP C) (aim s U V) g)
    (k : L.opt s (L.forcedLP C) (aim s U V) g) :
    L.opt t (L.LP C) (aim t U V) g ∧ L.opt t (L.forcedLP C) (aim t U V) g ∧
      plan L t C (aim t U V) 0 := by
  have o := (reg s (.self s)).word
  have w : L.Word t := ⟨o.order,o.bound,o.unique,fun i =>
    by rw [Spec.size,← a,← b];exact o.sizes _⟩
  have bound (u) (f : L.LP C u) : L.profit t u≤aim t U V := by
    rw [perBound w q,← sameRoom a b]
    exact (both reg d u f).1
  have j : L.profit t g=aim t U V := by
    rw [perTight w q,← sameRoom a b]
    exact ((tight reg d h.1.1).mp h.2.1).1
  refine ⟨⟨h.1,j,bound⟩,⟨k.1,j,fun x i => bound x (Mist.relax w i)⟩,?_⟩
  obtain ⟨p,v,e,c,_⟩ := (witnesses reg d).2.2.1
  have l : room L t U V (L.units p)=0 := by
    rw [add_zero] at c
    rw [← sameRoom a b,room,sizeCash,c,sub_self]
  have m := (perTight w q U V (L.units p)).mpr l
  rw [w.binary_profit,Nat.cast_inj] at m
  exact ⟨p,v,e,m⟩

include reg d in
theorem crossed {t : Spec} (a : s.a=t.a) (b : s.b=t.b) (q : pays t (!r)) :
    ∃ p v, Physical L p C v ∧ aim t U V<L.value t p := by
  have h := (offers reg d).2.2.1
  have w := (reg s (.self s)).word
  cases r
  · obtain ⟨p,v,c,l⟩ := (show offer L s C U V 0 s.a s.b 0 from h)
    have m := l.all w a b
    change t.y<t.x at q
    rw [Spec.x,Spec.y] at q
    simp only [aim,a,b,zero_mul,add_zero,zero_add] at m ⊢
    exact ⟨p,v,c,by omega⟩
  obtain ⟨p,v,c,l⟩ := (show offer L s C U V s.b 0 0 s.a from h)
  have m := l.all w a b
  change t.x<t.y at q
  rw [Spec.x,Spec.y] at q
  simp only [aim,a,b,zero_mul,add_zero,zero_add] at m ⊢
  exact ⟨p,v,c,by omega⟩

end Axis

end

end Twin.Rays
