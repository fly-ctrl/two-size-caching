import Twin.Dynamic
import Twin.Overlap

/-!
The original graph predicate is equivalent to all three target decisions.
In particular the cache instances are two lists with IDs and sizes only.
-/
namespace Twin.Chain
open Series Line
variable {k v : ℕ} (C : Chain k v) (s : Spec) (r : ℕ)

def conflicts := (C.layout s r).graph
def path := route s (C.conflicts s r) (4*k) r
def text := output s (C.conflicts s r) (4*k) r
def profitTarget := score s (C.conflicts s r) (4*k) r
def limit := cheap s (C.conflicts s r) (4*k) r
def limitForced := full s (C.conflicts s r) (4*k) r

theorem decisions (hk : 0 < k) (hr : 0 < r) :
    let L := C.path s r
    let W := C.text s r
    L.Word s ∧ W.Twice s ∧ (W.expand s).Twice s ∧
    (C.Clique r ↔ L.PathYes s (4*k*s.L) (C.profitTarget s r)) ∧
    (C.Clique r ↔ W.CacheYes s false (4*k*s.L) (C.limit s r)) ∧
    (C.Clique r ↔ (W.expand s).CacheYes s true (4*k*s.L+s.b) (C.limitForced s r)) := by
  have e := C.reduction s hk hr
  obtain ⟨a,b,p,q⟩ := lists s (C.conflicts s r) (4*k) r (positive s r hk) hr
  exact ⟨indices _ _ _ _,a,b,e.trans (path_iff _ _ _ _ hr),e.trans p,e.trans q⟩

abbrev ids := (network s (C.conflicts s r) (4*k) r).Id

noncomputable def certificate :=
  point s (C.conflicts s r) (4*k) r (padded s r)

theorem certificates (hr : 0 < r) :
    let L := C.path s r
    let z := C.profitTarget s r
    let f := C.certificate s r
    (∀ i, f i = 0 ∨ f i = (s.a:ℝ)) ∧
    L.opt s (L.LP (4*k*s.L)) z f ∧
    (L.pad s).opt s ((L.pad s).forcedLP (4*k*s.L+s.b))
      (z + guardValue (C.ids s r) s) (fill s f) := by
  refine ⟨?_,optimum s _ _ _ (padded s r) hr,optimum_forced s _ _ _ (padded s r) hr⟩
  intro i
  unfold certificate point Net.ticket
  split <;> simp

theorem exact (hk : 0 < k) (hr : 0 < r) :
    let L := C.path s r
    let P := L.pad s
    let f := C.certificate s r
    (C.Clique r ↔ ∃ p, L.LP (4*k*s.L) (L.units p) ∧
      L.profit s (L.units p) = L.profit s f) ∧
    (C.Clique r ↔ ∃ p, P.forcedLP (4*k*s.L+s.b) (P.units p) ∧
      P.profit s (P.units p) = P.profit s (fill s f)) := by
  dsimp only
  have a := indices s (C.conflicts s r) (4*k) r
  have d := C.reduction s hk hr
  have h := ne s (C.conflicts s r) (4*k) r (positive s r hk)
  have b : Nonempty (More (C.ids s r)) := h.map Sum.inl
  obtain ⟨_,o,m⟩ := C.certificates s r hr
  have u := d.trans (path_iff _ _ _ _ hr)
  change C.Clique r ↔ (C.path s r).PathYes s (4*k*s.L) (C.profitTarget s r) at u
  change (C.path s r).Word s at a
  have e := u.trans ((a.mandatory h _ _).symm.trans (a.expanded.cache_iff b _ _ _))
  constructor
  · rw [u,PathYes]
    apply exists_congr
    intro p
    apply Iff.intro
    · rintro ⟨v,g⟩
      have ok := ((C.path s r).binary p).mpr v
      refine ⟨ok,le_antisymm ?_ ?_⟩
      · rw [o.2.1]
        exact o.2.2 _ ok
      · rw [a.binary_profit,o.2.1]
        exact Nat.cast_le.mpr g
    · rintro ⟨v,g⟩
      rw [a.binary_profit,o.2.1,Nat.cast_inj] at g
      exact ⟨((C.path s r).binary p).mp v,g.ge⟩
  · rw [e]
    apply exists_congr
    intro p
    apply Iff.intro
    · rintro ⟨v,g⟩
      have ok := (((C.path s r).pad s).forced_binary p _).mpr v
      refine ⟨ok,le_antisymm ?_ ?_⟩
      · rw [m.2.1]
        exact m.2.2 _ ok
      · rw [a.expanded.binary_profit,m.2.1]
        exact Nat.cast_le.mpr g
    · rintro ⟨v,g⟩
      rw [a.expanded.binary_profit,m.2.1,Nat.cast_inj] at g
      exact ⟨(((C.path s r).pad s).forced_binary p _).mp v,g.ge⟩

def nJobs (s : Spec) (n r : ℕ) :=
  n*s.h + (r*((n*n*s.h+1)*(n*n+1)))*(n*(s.m+2*s.h)+1)

theorem dimensions :
    let N := 4*k*((r+1)*max v s.m)
    Fintype.card (C.ids s r) ≤ nJobs s N r := by
  dsimp only
  have hk : 4*k ≤ columns s k v r :=
    (Nat.le_mul_of_pos_right _ s.m_pos).trans (padded s r)
  exact job_bound s (C.conflicts s r) _ r hk

end Twin.Chain
