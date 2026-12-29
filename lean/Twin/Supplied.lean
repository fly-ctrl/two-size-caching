import Twin.Window

namespace Twin
open Line

namespace Net
variable {N : Net} {s : Spec} {w T : ℕ}

theorem Ordered.emit_eq (a : N.Ordered s w T) :
    N.emit w = Wire.encode a.word.input N.num := by
  have h : ∀ i j, Rank.key (N.tag w) N.num.events i <
      Rank.key (N.tag w) N.num.events j → a.word.slot i < a.word.slot j :=
    fun _ _ g => Rank.mono _ _ g
  rw [emit,Number.list_eq,CachedKey.sorted_eq,order_eq _ _ a.word.slot h,List.map_ofFn]
  rfl

def format (N : Net) (w : ℕ) (s : Spec) : Prop :=
  let U := N.emit w
  let V := U.expand s
  U.sizes.length = N.count ∧ U.trace.length = 2*N.count ∧
  V.sizes.length = 3*N.count ∧ V.trace.length = 6*N.count

theorem Ordered.format (a : N.Ordered s w T) : N.format w s := by
  unfold Net.format
  dsimp only
  rw [a.emit_eq,Wire.expand_eq _ a.word]
  simp only [Wire.encode,List.length_ofFn,Word.input]
  rw [Fintype.card_sum,Fintype.card_fin]
  rw [more_length]
  unfold Line.length Net.count
  omega

end Net

namespace Series
open Sequence

theorem big_column {n : ℕ} (s : Spec) (A : Tests n) (v : Fin n) :
    ∃ i, Track.mask s 0 A i = true ∧ ((build s 0 A).job i).i = v.val+1 ∧
      ((build s 0 A).job i).d = s.b := by
  let j : (check s n 0).net.Id := ⟨v,⟨0,s.h_pos⟩⟩
  have e : Track.single (check s n 0) j = true := (Track.single_eq _).mpr rfl
  cases A with
  | nil => exact ⟨j,e,rfl,rfl⟩
  | cons M A => exact ⟨Sum.inl j,e,rfl,rfl⟩

theorem fractional {n : ℕ} (s : Spec) (F : ℕ → Graph n) (k r : ℕ)
    (h : k*s.m ≤ n) (hk : 0 < k) :
    ∃ i, (route s F k r).size i = s.b ∧ point s F k r h i = s.a := by
  let y : Fin (k*s.m) := ⟨0,Nat.mul_pos hk s.m_pos⟩
  let v := y.castLE h
  have e : v ∈ Reduction.activeSet s k h := Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩
  obtain ⟨j,a,b,c⟩ := big_column s (blocks s F k 0 r) v
  exact ⟨j,c,if_pos ⟨a,v,e,b⟩⟩

end Series
end Twin
