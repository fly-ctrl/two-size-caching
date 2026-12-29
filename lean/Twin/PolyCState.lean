import Twin.PolyHard

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

structure Input where
  data : Data
  guess : ℕ → Bool

structure Store where
  reg : ℕ → ℕ
  out : ℕ → Option Bool

def init : Store := ⟨fun _ => 0,fun _ => none⟩

def Store.set (s : Store) (i a : ℕ) : Store := ⟨Function.update s.reg i a,s.out⟩
def Store.put (s : Store) (i : ℕ) (b : Bool) : Store :=
  ⟨s.reg,Function.update s.out (s.reg i) (some b)⟩

def Store.clear (s : Store) (k : ℕ) := ∀ i, k≤i → s.reg i=0
def Store.small (s : Store) (n : ℕ) := ∀ i, s.reg i≤n

namespace Store
variable {s : Store} {k m i j a : ℕ}
@[simp] theorem get (s : Store) (k a : ℕ) : (s.set k a).reg k=a := Function.update_self _ _ _
theorem other (s : Store) (a : ℕ) (d : i≠k) : (s.set k a).reg i=s.reg i :=
  Function.update_of_ne d _ _
@[simp] theorem twice (s : Store) (i a b : ℕ) : (s.set i a).set i b=s.set i b := by
  simp [set]
@[simp] theorem self (s : Store) (i : ℕ) : s.set i (s.reg i)=s := by simp [set]
theorem same (h : s.reg i=a) : s.set i a=s := by rw [← h,self]
theorem swap (s : Store) (a b : ℕ) (d : i≠j) :
    (s.set i a).set j b=(s.set j b).set i a := by
  simp only [set]
  congr 1
  exact Function.update_comm d _ _ _

theorem clear.mono (c : s.clear k) (h : k≤i) : s.clear i := fun _ a => c _ (h.trans a)
theorem clear.high (c : s.clear k) (a : ℕ) : (s.set k a).clear (k+1) := by
  intro i h
  rw [other _ _ (by omega)]
  exact c i (by omega)

theorem small.mono (c : s.small m) (h : m≤k) : s.small k :=
  fun _ => (c _).trans h
theorem small.set (c : s.small m) (k : ℕ) (h : a≤m) : (s.set k a).small m := by
  intro i
  by_cases e : i=k
  · rw [e,get]; exact h
  rw [other _ _ e]
  exact c i
end Store

theorem initial_empty : init.clear 0 := fun _ _ => rfl
theorem initial_small : init.small 0 := fun _ => le_rfl

end Counter

end
end Twin.Poly

