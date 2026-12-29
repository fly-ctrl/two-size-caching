import Twin.PrintGuard

/-! End-to-end equivalences on a pair of lists, with no date or graph data in the target. -/
namespace Twin.Reduction
open Line

variable {n : ℕ} (s : Spec) (G : Graph n) (k : ℕ)

def bypassWire := (net s G k).emit (n+1)
def mandatoryWire := (bypassWire s G k).expand s

theorem bypass_eq :
    bypassWire s G k = Wire.encode (optionalInput s G k) (net s G k).num :=
  (valid s G k).emit_eq

theorem mandatory_eq : mandatoryWire s G k =
    Wire.encode (forcedInput s G k) (Wire.more (net s G k).num) := by
  rw [mandatoryWire,bypass_eq]
  exact Wire.expand_eq _ (word s G k)

theorem graphs_on_lists (hn : 0 < n) :
    let A := bypassWire s G k
    let B := mandatoryWire s G k
    A.Twice s ∧ B.Twice s ∧
    (G.Independent k ↔ A.CacheYes s false (cap s k) (optionalBudget s G k)) ∧
    (G.Independent k ↔ B.CacheYes s true (cap s k+s.b) (forcedBudget s G k)) := by
  dsimp only
  rw [bypass_eq,mandatory_eq]
  obtain ⟨o,h⟩ := graph_optional s G k hn
  obtain ⟨p,j⟩ := graph_forced s G k hn
  exact ⟨Wire.twice o _,Wire.twice p _,h.trans (Wire.iff_cache _ _ _ _ _ _),
    j.trans (Wire.iff_cache _ _ _ _ _ _)⟩

theorem wire_sizes :
    let J := (net s G k).count
    let A := bypassWire s G k
    let B := mandatoryWire s G k
    A.sizes.length = J ∧ A.trace.length = 2*J ∧
    B.sizes.length = 3*J ∧ B.trace.length = 6*J := by
  dsimp only
  rw [bypass_eq,mandatory_eq]
  simp only [Wire.encode,List.length_ofFn]
  obtain ⟨h,p⟩ := request_lengths s G k
  rw [h,p]
  unfold Net.count
  rw [Fintype.card_sum,Fintype.card_fin]
  unfold length
  omega

/-- Executable output. In order, these are the optional and mandatory instances,
their capacities, their miss-cost limits, and the path profit target. -/
def exportLists :=
  let w := bypassWire s G k
  (w, w.expand s, cap s k, cap s k + s.b, optionalBudget s G k, forcedBudget s G k, target s G k)

end Twin.Reduction
