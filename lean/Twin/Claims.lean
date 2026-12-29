import Twin.Floors
import Twin.Compact

/-!
Combined statements. The same construction supplies a certified LP vertex
and an integral plan whose shortfall depends only on the fixed alphabet.
-/
namespace Twin
open Line Series

namespace Wrap

variable {n : ℕ} (s : Spec) (F : ℕ → Graph n) (k r : ℕ)

def path := route s (stages F k) k (r+2)
def trace := output s (stages F k) k (r+2)
def value := score s (stages F k) k (r+2)
def bill := cheap s (stages F k) k (r+2)
def forcedBill := full s (stages F k) k (r+2)

def Result (P : Prop) : Prop :=
  let L := path s F k r
  let W := trace s F k r
  let C := k*s.L
  let z := value s F k r
  let b := bill s F k r
  let d := forcedBill s F k r
  L.Word s ∧ W.Twice s ∧ (W.expand s).Twice s ∧
  (P ↔ L.PathYes s C z) ∧ (P ↔ W.CacheYes s false C b) ∧
  (P ↔ (W.expand s).CacheYes s true (C+s.b) d) ∧
  (∃ p, L.Fits p C ∧ L.value s p + s.gap = z) ∧
  W.Bill s false C (b+s.gap) ∧ (W.expand s).Bill s true (C+s.b) (d+s.gap) ∧
  (∀ u, W.CacheYes s false C u → b ≤ u) ∧
  (∀ u, (W.expand s).CacheYes s true (C+s.b) u → d ≤ u)

theorem result {P : Prop} (hn : 0 < n) (hk : 2 ≤ k)
    (a : P ↔ Has s F k r) : Result s F k r P := by
  have t : 0 < slots n k := by unfold slots; omega
  have u := a.trans (iff_body s F r hk)
  obtain ⟨l,p,x,y⟩ := lists s (stages F k) k (r+2) t (by omega)
  obtain ⟨e,f⟩ := candidate_bills s F r hn hk
  exact ⟨indices _ _ _ _,l,p,u.trans (path_iff _ _ _ _ (by omega)),u.trans x,u.trans y,
    candidate s F r hn (by omega),e,f,lower_cost _ _ _ _⟩

theorem vertices (h : k*s.m ≤ slots n k) :
    let L := path s F k r
    let z := value s F k r
    let y := point s (stages F k) k (r+2) h
    let q := guardValue (network s (stages F k) k (r+2)).Id s
    (∀ i, y i = 0 ∨ y i = (s.a:ℝ)) ∧
    L.opt s (L.LP (k*s.L)) z y ∧
    (L.pad s).opt s ((L.pad s).forcedLP (k*s.L+s.b)) (z+q) (fill s y) := by
  refine ⟨?_,optimum _ _ _ _ h (by omega),optimum_forced _ _ _ _ h (by omega)⟩
  intro i
  unfold point Net.ticket
  split <;> simp

theorem Result.one {P : Prop} (a : Result s F k r P) (unit : s.gap = 1) :
    let L := path s F k r
    let W := trace s F k r
    let C := k*s.L
    let z := value s F k r
    let b := bill s F k r
    let d := forcedBill s F k r
    (P → W.Minimum s false C b ∧ (W.expand s).Minimum s true (C+s.b) d) ∧
    (¬P → W.Minimum s false C (b+1) ∧ (W.expand s).Minimum s true (C+s.b) (d+1)) ∧
    (¬P → (∃ p, L.Fits p C ∧ L.value s p + 1 = z) ∧
       ∀ p, L.Fits p C → L.value s p + 1 ≤ z) := by
  obtain ⟨_,_,_,b,u,v,p,q,m,l,j⟩ := a
  rw [unit] at p q m
  obtain ⟨a1,a2⟩ := Wire.one_step u q l
  obtain ⟨b1,b2⟩ := Wire.one_step v m j
  refine ⟨fun h => ⟨a1 h,b1 h⟩,fun h => ⟨a2 h,b2 h⟩,fun h => ⟨p,?_⟩⟩
  intro x g
  exact lt_of_not_ge fun e => h (b.mpr ⟨x,g,e⟩)

theorem singleton (G : Graph n) :
    G.Independent k ↔ Has s (fun _ => G) k 1 := by
  constructor
  · rintro ⟨S,h,f⟩
    exact ⟨fun _ => S,⟨fun _ _ _ => ⟨h,f⟩,fun _ _ _ => Row.below.refl _⟩⟩
  · rintro ⟨S,h⟩
    exact ⟨S 0,h.localSet 0 le_rfl (by decide)⟩

theorem independent (G : Graph n) (hn : 0 < n) (hk : 2 ≤ k) :
    Result s (fun _ => G) k 1 (G.Independent k) :=
  result _ _ _ _ hn hk (singleton s k G)

theorem chained {v : ℕ} (C : Chain k v) (hv : 0 < v) (hk : 0 < k) (hr : 0 < r) :
    Result s (C.small s r) (4*k) r (C.Clique r) :=
  result _ _ _ _ (by omega) (by omega) (C.compact_iff s r hk hr)

theorem dimensions :
    (network s (stages F k) k (r+2)).count ≤ Chain.nJobs s (slots n k) (r+2) :=
  job_bound s _ _ _ (by unfold slots; omega)

end Wrap
end Twin
