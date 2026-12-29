import Twin.Split
import Twin.Pad

/-!
End-to-end results. No plan, test, invariant, numbering or cache trace appears
as a hypothesis in the final graph equivalences.
-/
namespace Twin
namespace Reduction
open Sequence Line
variable {n : ℕ} (s : Spec) (G : Graph n) (k : ℕ)

theorem nonempty (hn : 0 < n) : Nonempty (net s G k).Id := by
  have h (A : Tests n) : Nonempty (build s 0 A).Id := by
    let i : (check s n 0).net.Id := ⟨⟨0,hn⟩,⟨0,s.h_pos⟩⟩
    cases A with
    | nil => exact ⟨i⟩
    | cons M A => exact ⟨Sum.inl i⟩
  exact h _

def optionalInput := (word s G k).input
def forcedInput := (word s G k).expanded.input
def optionalBudget := (path s G k).budget s (target s G k)
def forcedBudget :=
  ((path s G k).pad s).budget s (target s G k + guardValue (net s G k).Id s)

theorem graph_optional (hn : 0 < n) :
    (optionalInput s G k).Twice s ∧
    (G.Independent k ↔
      (optionalInput s G k).CacheYes s false (cap s k) (optionalBudget s G k)) :=
  ⟨(word s G k).input_twice, (graph_path s G k).trans
    ((word s G k).bypass (nonempty s G k hn) _ _).symm⟩

theorem graph_forced (hn : 0 < n) :
    (forcedInput s G k).Twice s ∧
    (G.Independent k ↔
      (forcedInput s G k).CacheYes s true (cap s k + s.b) (forcedBudget s G k)) :=
  ⟨(word s G k).expanded.input_twice, (graph_path s G k).trans
    ((word s G k).mandatory (nonempty s G k hn) _ _).symm⟩

/-- The question about 1 and 2, with arbitrary positive integer normalized fees. -/
def oneTwo (u v : ℕ) (hu : 0 < u) (hv : 0 < v) : Spec :=
  ⟨1,2,u,v,by decide,by decide,hu,hv⟩

theorem graph12 (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (hn : 0 < n) :
    let d := oneTwo u v hu hv
    (path d G k).Word d ∧
    (optionalInput d G k).Twice d ∧ (forcedInput d G k).Twice d ∧
    (G.Independent k ↔ (path d G k).PathYes d (2*k) (target d G k)) ∧
    (G.Independent k ↔ (optionalInput d G k).CacheYes d false (2*k) (optionalBudget d G k)) ∧
    (G.Independent k ↔ (forcedInput d G k).CacheYes d true (2*k+2) (forcedBudget d G k)) := by
  let d := oneTwo u v hu hv
  have e : cap d k = 2*k := by
    have hL : d.L = 2 := by change Nat.lcm 1 2 = 2; simp
    rw [cap, hL, Nat.mul_comm]
  have o := graph_optional d G k hn
  have f := graph_forced d G k hn
  have p := graph_path d G k
  rw [e] at p o f
  exact ⟨word d G k, o.1, f.1, p, o.2, f.2⟩

theorem request_lengths :
    (optionalInput s G k).len = (net s G k).count * 2 ∧
    (forcedInput s G k).len = 3 * ((net s G k).count * 2) :=
  ⟨rfl, more_length _⟩

theorem trials_bound (hk : k ≤ n) :
    trials s G k ≤ (n*n*s.h + 1) * (n*n + 1) := by
  have edgeCount : G.edges.card ≤ n*n := by
    apply le_trans (Finset.card_filter_le _ _)
    simp
  apply Nat.mul_le_mul
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n hk)) _
  · exact Nat.add_le_add_right edgeCount _

def maxJobs (s : Spec) (n : ℕ) :=
  n*s.h + ((n*n*s.h + 1) * (n*n+1)) * (n*(s.m + 2*s.h)+1)

theorem jobs_bound (hk : k ≤ n) :
    (net s G k).count ≤ maxJobs s n := by
  have h := jobs s G k
  apply le_trans (by omega :
    (net s G k).count ≤ n*s.h + trials s G k * (n*(s.m + 2*s.h) + 1))
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (trials_bound s G k hk)) _

theorem target_bound (hk : k ≤ n) :
    target s G k ≤ n * (s.h*s.cb +
      ((n*n*s.h+1)*(n*n+1)) * (s.m*s.ca + 2*s.h*s.cb)) :=
  Nat.mul_le_mul hk (Nat.add_le_add_left (Nat.mul_le_mul_right _ (trials_bound s G k hk)) _)

theorem all_bound {I : Type} [Fintype I] (L : Line I) (Z : ℕ) :
    L.budget s Z ≤ 2 * (Fintype.card I * (s.ca + s.cb)) := by
  refine le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left 2 ?_)
  calc
    _ ≤ ∑ _i : I, (s.ca+s.cb) := by
      apply Finset.sum_le_sum
      intro i _
      unfold Spec.fee
      split <;> omega
    _ = _ := by simp

theorem budgets_bound (hk : k ≤ n) :
    optionalBudget s G k ≤ 2 * (maxJobs s n * (s.ca + s.cb)) ∧
    forcedBudget s G k ≤ 2 * ((3*maxJobs s n) * (s.ca + s.cb)) := by
  have h := jobs_bound s G k hk
  constructor
  · exact (all_bound s _ _).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))
  apply (all_bound s _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  rw [Fintype.card_sum, Fintype.card_fin]
  unfold length
  unfold Net.count at h
  omega

end Reduction
end Twin
