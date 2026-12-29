import Twin.PaceMemoryBack

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace RAM

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

def Accessible (R : D → Env) (m : D → Device) :=
  Easy R (fun x => (m x).words) ∧
  Easy R (fun x => (m x).limit) ∧
  Easy R (fun x => (m x).turns) ∧
  (∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃p : T → D⦄, View R V p →
    ∀ ⦃t r : T → ℕ⦄, Easy V t → Easy V r →
      Easy V (fun x => (m (p x)).addr (t x) (r x))) ∧
  (∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃p : T → D⦄, View R V p →
    ∀ ⦃t r : T → ℕ⦄, Easy V t → Easy V r →
      Easy V (fun x => (m (p x)).peer (t x) (r x))) ∧
  ∀ ⦃T : Type⦄ ⦃V : T → Env⦄ ⦃p : T → D⦄, View R V p →
    ∀ ⦃t r a b s z : T → ℕ⦄, Easy V t → Easy V r → Easy V a →
      Easy V b → Easy V s → Easy V z →
      Fast V (fun x => (m (p x)).test (t x) (r x) (a x) (b x) (s x) (z x))

variable {m : D → Device}
namespace Accessible
variable (u : Accessible R m)
include u
theorem readable : Readable R (fun x => (m x).schema) := by
  obtain ⟨w,l,h,k,g,q⟩ := u
  refine ⟨w,l.mul (l.mul l),h,?_,?_,?_⟩
  · intro T V p v t i z a b c
    have d := v l
    have r := c.mod d
    have f := c.div d
    have j := f.mod d
    have e := f.div d
    have l₁ := (r.lt d)
    have l₂ := (j.lt d)
    have l₃ := (e.lt d)
    have z₀ := a.zero.imp (r.zero.and e.zero)
    have b₁ := (k v a r).lt (v w)
    have b₂ := (g v a r).lt (v w)
    have b₃ := (b.eq (g v a r)).imp (e.eq j)
    exact l₁.and (l₂.and (l₃.and (z₀.and ((a.lt (v h)).imp (b₁.and (b₂.and b₃))))))
  · intro T V p v t i z j y _ _ c _ e
    have d := v l
    exact ((c.mod d).eq (e.mod d)).and (((c.div d).mod d).eq ((e.div d).mod d))
  intro T V p v t i z j y a b c d e
  have n := v l
  have r := c.mod n
  have f := c.div n
  have u := f.div n
  have w := (e.div n).div n
  have a₁ := (b.eq (k v a r)).imp (q v a r u (f.mod n) (e.mod n) w)
  have a₂ := (b.ne (k v a r)).imp (w.eq u)
  exact (b.eq d).imp (a₁.and a₂)
end Accessible

theorem compile {enc : D → Data} (a : Accessible (byte enc) m) (s : Spec) (w : Want)
    (l : ∀ x, 0<(m x).words) (h : ∀ x, 0<(m x).turns) :
    Translates enc (fun x => (m x).yes) s w (fun x => 4*(m x).words*s.L+extra s w) :=
  (a.readable.compile s w l h).congr fun x => Device.exactness (l x)

end RAM

end
end Twin.Pace

