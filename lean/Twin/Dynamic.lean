import Twin.Series
import Twin.ExportLP

/-!
Compile a series to a path, to actual request lists and to LP optima.
No new gadget is needed between periods.
-/
namespace Twin.Series
open Row Line Sequence

variable {n : ℕ} (s : Spec) (F : ℕ → Graph n) (k r : ℕ)

def network := build s 0 (blocks s F k 0 r)
def score :=
  k * (s.h*s.cb + (blocks s F k 0 r).length * (s.m*s.ca + 2*s.h*s.cb))
def route := (network s F k r).splitLine (n+1)
def output := (network s F k r).emit (n+1)
def cheap := (route s F k r).budget s (score s F k r)
def full := ((route s F k r).pad s).budget s
  (score s F k r + guardValue (network s F k r).Id s)

theorem valid :
    (network s F k r).Good s (n+1) 0 (terminal s 0 (blocks s F k 0 r)) := good _ _ _

theorem indices : (route s F k r).Word s := (valid s F k r).word

theorem ne (hn : 0 < n) : Nonempty (network s F k r).Id := by
  have h (A : Tests n) : Nonempty (build s 0 A).Id := by
    let i : (check s n 0).net.Id := ⟨⟨0,hn⟩,⟨0,s.h_pos⟩⟩
    cases A with
    | nil => exact ⟨i⟩
    | cons M A => exact ⟨Sum.inl i⟩
  exact h _

theorem area :
    s.scale * score s F k r = terminal s 0 (blocks s F k 0 r) * (k*s.L) := by
  simp only [terminal, score, duration, Nat.zero_add, Spec.x, Spec.y, Spec.scale]
  calc
    _ = k * (s.a*s.cb*(s.b*s.h) +
        (blocks s F k 0 r).length * (s.b*s.ca*(s.a*s.m) + 2*s.a*s.cb*(s.b*s.h))) := by ring
    _ = _ := by rw [s.a_mul_m,s.b_mul_h]; ring

theorem path_iff (hr : 0 < r) :
    Has s F k r ↔ (route s F k r).PathYes s (k*s.L) (score s F k r) := by
  have a (p : (network s F k r).Pick) :
      (network s F k r).Packed p (k*s.L) 0 (terminal s 0 (blocks s F k 0 r)) ↔
      (route s F k r).Fits p (k*s.L) ∧ score s F k r ≤ (route s F k r).value s p := by
    rw [(valid s F k r).packed_iff,← area, Nat.mul_le_mul_left_iff s.scale_pos,
      (valid s F k r).split_fit]
    rfl
  constructor
  · rintro ⟨S,h⟩
    obtain ⟨p,t,_⟩ := forward h hr 0
    exact ⟨p,(a p).mp t⟩
  · rintro ⟨p,b⟩
    obtain ⟨_,_,q,_⟩ := extract ((a p).mpr b)
    obtain ⟨S,h,_⟩ := backward q hr
    exact ⟨S,h⟩

theorem lists (hn : 0 < n) (hr : 0 < r) :
    let W := output s F k r
    W.Twice s ∧ (W.expand s).Twice s ∧
    (Has s F k r ↔ W.CacheYes s false (k*s.L) (cheap s F k r)) ∧
    (Has s F k r ↔ (W.expand s).CacheYes s true (k*s.L+s.b) (full s F k r)) := by
  have a := indices s F k r
  have w : output s F k r = Wire.encode a.input (network s F k r).num :=
    (valid s F k r).emit_eq
  dsimp only
  rw [w,Wire.expand_eq _ a]
  have h := ne s F k r hn
  exact ⟨Wire.twice a.input_twice _, Wire.twice a.expanded.input_twice _,
    (path_iff s F k r hr).trans ((a.bypass h _ _).symm.trans (Wire.iff_cache _ _ _ _ _ _)),
    (path_iff s F k r hr).trans ((a.mandatory h _ _).symm.trans (Wire.iff_cache _ _ _ _ _ _))⟩

theorem blocks_bound (hk : k ≤ n) (l : ℕ) :
    (blocks s F k l r).length ≤ r*((n*n*s.h+1) * (n*n+1)) := by
  induction r generalizing l with
  | zero => simp [blocks]
  | succ r ih =>
    rw [blocks,List.length_append,Reduction.tests_len,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih _) (Reduction.trials_bound s _ _ hk)

theorem job_bound (hk : k ≤ n) :
    (network s F k r).count ≤
      n*s.h + (r*((n*n*s.h+1)*(n*n+1)))*(n*(s.m+2*s.h)+1) := by
  have h := Sequence.count s 0 (blocks s F k 0 r)
  unfold network
  exact (Nat.le_add_right _ _).trans (h.le.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (blocks_bound s F k r hk 0)) _))

theorem blank (hr : 0 < r) : ∅ ∈ blocks s F k 0 r := by
  cases r with
  | zero => omega
  | succ r =>
    rw [blocks,List.mem_append]
    exact Or.inl (Reduction.blank_mem _ _ _)

noncomputable def point (h : k*s.m ≤ n) :=
  (network s F k r).ticket (Track.mask s 0 (blocks s F k 0 r)) s (Reduction.activeSet s k h)

theorem optimum (h : k*s.m ≤ n) (hr : 0 < r) :
    let L := route s F k r
    L.opt s (L.LP (k*s.L)) (score s F k r) (point s F k r h) := by
  have tracks := Track.tracks s 0 (blocks s F k 0 r)
  have anchors := Track.anchor s 0 _ (blank s F k r hr)
  have c : (Reduction.activeSet s k h).card * s.a = k*s.L := by
    rw [Reduction.card_active,Nat.mul_assoc,Nat.mul_comm s.m,s.a_mul_m]
  exact tracks.optimum (valid s F k r) (by omega) anchors _ c (area s F k r)

theorem optimum_forced (h : k*s.m ≤ n) (hr : 0 < r) :
    let P := (route s F k r).pad s
    P.opt s (P.forcedLP (k*s.L+s.b)) (score s F k r + guardValue (network s F k r).Id s)
      (fill s (point s F k r h)) :=
  (indices s F k r).opt_pad (optimum s F k r h hr)

end Twin.Series
