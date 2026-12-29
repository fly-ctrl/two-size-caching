import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
Explicit numbering for the construction and for serializing the final word.
No arbitrary enumeration is used to break ties. Inversion scans a finite set.
-/
namespace Twin

def orderBy {I : Type} (f : I → ℕ) (h : Function.Injective f) (S : Finset I) :=
  letI : LinearOrder I := LinearOrder.lift' f h
  S.sort (· ≤ ·)

variable {I : Type} {f : I → ℕ} {h : Function.Injective f} {S : Finset I}

@[simp] theorem mem_orderBy {i : I} : i ∈ orderBy f h S ↔ i ∈ S := by
  unfold orderBy
  simp

@[simp] theorem length_orderBy : (orderBy f h S).length = S.card := by
  unfold orderBy
  simp

theorem pair_orderBy : List.Pairwise (fun i j => f i ≤ f j) (orderBy f h S) := by
  let _ : LinearOrder I := LinearOrder.lift' f h
  exact S.pairwise_sort (· ≤ ·)

theorem nodup_orderBy : (orderBy f h S).Nodup := by
  let _ : LinearOrder I := LinearOrder.lift' f h
  exact S.sort_nodup (· ≤ ·)

namespace Rank

theorem radix {x y a b w : ℕ} (h : x < y) (ha : a < w) :
    x*w + a < y*w + b := by
  have g := Nat.mul_le_mul_right w (show x+1 ≤ y from h)
  rw [Nat.add_mul, one_mul] at g
  omega

def pair {n : ℕ} (p : Fin n × Fin n) := p.1.val*n+p.2.val

theorem pair_inj {n} : Function.Injective (@pair n) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ g
  change i.val*n+j.val = k.val*n+l.val at g
  rcases lt_trichotomy i k with e|rfl|e
  · have := radix (b:=l.val) e j.isLt
    omega
  · simp only [Prod.mk.injEq, true_and]
    exact Fin.ext (Nat.add_left_cancel g)
  · have := radix (b:=j.val) e l.isLt
    omega

end Rank

variable [Fintype I]

def scan {m : ℕ} (g : I → Fin m) (b : Function.Bijective g) (t : Fin m) : I :=
  Finset.univ.choose (fun i => g i = t) (by
    obtain ⟨i,e⟩ := b.2 t
    exact ⟨i,⟨Finset.mem_univ _,e⟩,fun j hj => b.1 (hj.2.trans e.symm)⟩)

theorem scan_spec {m : ℕ} (g : I → Fin m) (b : Function.Bijective g) (t : Fin m) :
    g (scan g b t) = t := by
  unfold scan
  exact (Finset.choose_spec (fun i => g i = t) Finset.univ _).2

def scanEquiv {m : ℕ} (g : I → Fin m) (b : Function.Bijective g) : I ≃ Fin m where
  toFun := g
  invFun := scan g b
  left_inv i := b.1 (scan_spec g b (g i))
  right_inv := scan_spec g b

structure Number (I : Type) [Fintype I] where
  code : I → ℕ
  bound : ∀ i, code i < Fintype.card I
  unique : Function.Injective code

namespace Number
variable {J : Type} [Fintype J] (a : Number I) (b : Number J)

def bij : I ≃ Fin (Fintype.card I) :=
  let g := fun i => (⟨a.code i, a.bound i⟩ : Fin (Fintype.card I))
  scanEquiv g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨fun _ _ e => a.unique (congrArg Fin.val e),by simp⟩)

def sum : Number (I ⊕ J) where
  code := let d := Fintype.card I
          Sum.elim a.code fun j => d + b.code j
  bound := by
    rintro (i|j) <;> rw [Fintype.card_sum]
    · exact (a.bound i).trans_le (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left (b.bound j) _
  unique := by
    rintro (i|j) (k|l) e <;> simp only [Sum.elim_inl,Sum.elim_inr] at e
    · exact congrArg Sum.inl (a.unique e)
    · have := a.bound i
      omega
    · have := a.bound k
      omega
    · exact congrArg Sum.inr (b.unique (Nat.add_left_cancel e))

def events : Number (I × Bool) where
  code := fun p => 2 * a.code p.1 + if p.2 then 1 else 0
  bound := by
    rintro ⟨i,b⟩
    have := a.bound i
    rw [Fintype.card_prod,Fintype.card_bool]
    cases b <;> simp <;> omega
  unique := by
    rintro ⟨i,b⟩ ⟨j,c⟩ e
    cases b <;> cases c <;> simp at e ⊢
    all_goals first | exact a.unique (by omega) | omega

def unit : Number Unit where
  code _ := 0
  bound _ := by simp
  unique _ _ _ := Subsingleton.elim _ _

def fin (m : ℕ) : Number (Fin m) where
  code := Fin.val
  bound i := by simpa only [Fintype.card_fin] using i.isLt
  unique := Fin.val_injective

end Number
end Twin
