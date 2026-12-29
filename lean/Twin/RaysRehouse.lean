import Twin.RaysStep

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Switch
open Mix
variable {s : Spec} {n C : ℕ} {V W F : Row n} {M : Finset (Fin n)}
    {a b : Fin n} (z : Switch s M V W a b) (t : ℕ)

def play (s : Spec) (M : Finset (Fin n)) (V W F : Row n) (t) : (net s M t).Pick :=
  Sum.elim (Sum.elim (Copy.get (Mix.first s M t) (V-F)) (Copy.get (Mix.last s M t) W))
    (fun _ => true)

def whereNew (s : Spec) (M : Finset (Fin n)) (V W F : Row n) (r : Fin n) (t) :
    (net s M t).Id → ℕ :=
  Sum.elim (Sum.elim (Copy.location (Mix.first s M t) (V-F) V)
    (Copy.location (Mix.last s M t) W W)) (fun _ => slot s V r)

include z in
theorem homes (h : Debit s M V F 0) (c : banded s C V) (d : banded s C W)
    {r : Fin n} (u : F r=s.a) :
    Stored (board s M t) C (play s M V W F t) (whereNew s M V W F r t) := by
  have e (v) : (V-F) v ≤ V v := Nat.sub_le _ _
  have f := h.first c t
  have l := last_supply d M t
  have q := f.seated e c (size_first _ _ _)
  have g := l.seated (V:=W) (fun _ => le_rfl) d (size_last _ _ _)
  have m : r∈M := ((h.legal r).resolve_left (by rw [u];exact s.ha.ne')).1
  have w := slot_inside s c r
  refine (q.add g ?_).add (stored_back s c r t) ?_
  · intro i j _ _
    rcases z.clear (f.window e i) (l.window (V:=W) (fun _ => le_rfl) j) with y|y|⟨l,r⟩
    · exact .inl y
    · right;left
      exact .inr ⟨congrArg (mid s M t) y,le_of_eq (congrArg (fun v : Fin n => v.val+1) y)⟩
    exact .inr (.inl (.inl (show mid s M t i.1 < mid s M t j.1 by rw [l,r];exact z.early t)))
  rintro (i|i) j _ _
  · by_cases y : i.1=r
    · left;left
      refine (f.range V i).2.trans ?_
      change _≤slot s V r
      rw [Pi.sub_apply,y,u,slot,pre_step]
      have := h.le c r
      omega
    exact .inl ((f.window e i).apart w y)
  rcases z.clear w (l.window (V:=W) (fun _ => le_rfl) i) with y|y|⟨l,r'⟩
  · exact .inl y.symm
  · right;right
    exact .inr ⟨show t+s.x=mid s M t i.1 by simp [← y,mid,m],Nat.zero_le _⟩
  right;right;left
  change t+s.x<mid s M t i.1
  rw [r',← show mid s M t r=t+s.x by simp [mid,m],l]
  exact z.early t

end Switch

end

end Twin.Rays
