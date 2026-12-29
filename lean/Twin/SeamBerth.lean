import Twin.SeamLedger

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {N : Net} {s : Spec} {T C : ℕ} {p q : N.Pick}
variable {i j d e W n : ℕ} {x y : Fin T → ℕ}

def InCell (C d a : ℕ) := d∣a ∧ a+d≤C

structure Fitted (N : Net) (s : Spec) (p : N.Pick) (t C l i j m h : ℕ)
    (f : N.Id → ℕ) (u : Fin m → ℕ) (v : Fin h → ℕ) : Prop where
  lcell : ∀ k,InCell C s.a (u k)
  rcell : ∀ k,InCell C s.b (v k)
  llate : ∀ k : Fin m,i≤k.val → l≤u k
  rlate : ∀ k : Fin h,j≤k.val → l≤v k
  ll : ∀ k r,k≠r → Apart (u k) s.a (u r) s.a
  rr : ∀ k r,k≠r → Apart (v k) s.b (v r) s.b
  lr : ∀ k r,Apart (u k) s.a (v r) s.b
  fl : ∀ b k,p b=true → overlap N t b → Apart (f b) (N.job b).d (u k) s.a
  fr : ∀ b k,p b=true → overlap N t b → Apart (f b) (N.job b).d (v k) s.b

variable {f : N.Id → ℕ} {u : ∀ t,Fin (x t) → ℕ} {v : ∀ t,Fin (y t) → ℕ}

def lay (x : Fin T → ℕ) (u : ∀ t,Fin (x t) → ℕ) : Tickets x → ℕ := fun i => u i.1 i.2

theorem instant {t} {k : (daily d e x).Id} (z : overlap (daily d e x) t k) :
    k.1.val=t := by
  change k.1.val≤t ∧ t<k.1.val+1 at z
  omega

theorem dayApart {u : ∀ t,Fin (x t) → ℕ}
    (h : ∀ t k r,k≠r → Apart (u t k) d (u t r) d)
    {k r : Tickets x} (ne : k≠r) (g : k.1.val=r.1.val) :
    Apart (lay x u k) d (lay x u r) d := by
  rcases k with ⟨t,a⟩
  rcases r with ⟨z,b⟩
  have e : t=z := Fin.ext g
  subst z
  exact h _ _ _ fun e => ne (congrArg (Sigma.mk t) e)

theorem dayOther (h : ∀ t k r,Apart (u t k) d (v t r) e)
    {k : Tickets x} {r : Tickets y} (g : k.1.val=r.1.val) :
    Apart (lay x u k) d (lay y v r) e := by
  rcases k with ⟨t,a⟩
  rcases r with ⟨z,b⟩
  have l : t=z := Fin.ext g
  subst z
  exact h _ _ _

theorem dayLate (b : ∀ t k,e≤k.val → (if (t : Fin T).val+1=T then d else 0)≤u t k)
    (k : Tickets x) (m : k.1.val+1=T) (c : 0<(if k.2.val<e then 0 else 2)) : d≤lay x u k := by
  have g := b k.1 k.2 (by split at c <;> omega)
  rw [if_pos m] at g
  exact g

end
end Twin.Seam

