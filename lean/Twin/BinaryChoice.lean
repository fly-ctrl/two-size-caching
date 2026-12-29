import Twin.BinaryCache

namespace Twin.Binary
open Finset Poly
section

def target (s : Spec) : Option Bool → Bool → File → Prop
  | none, false => fun F => F.Path s
  | none, true => Pledge.fixedPath s
  | some b, false => fun F => F.Cache s b
  | some b, true => Relay.placed s b

def good (s : Spec) (F : File) :=
  F.full s ∧ ((F.m=F.n*2 ∧ F.line.Word s) ∨ F.W.Twice s)

def lowerFile (F : File) (t : ℕ) : File := ⟨F.W,min t F.C,min t F.Z⟩

variable {s : Spec} {F : File} {t : ℕ} {m : Option Bool} {b : Bool}

theorem target_good (a : target s m b F) : good s F := by
  cases m <;> cases b
  · exact ⟨a.1,.inl ⟨a.2.1,a.2.2.1⟩⟩
  · exact ⟨a.1,.inl ⟨a.2.1,a.2.2.1⟩⟩
  · exact ⟨a.1,.inr a.2.1⟩
  exact ⟨a.1,.inr a.2.1⟩

theorem full (e : Enough s F.n t) : (lowerFile F t).full s ↔ F.full s := by
  apply and_congr_left'
  change (s.b≤min t F.C) ↔ _
  exact ⟨fun h => h.trans (min_le_right _ _),le_min e.large.le⟩

theorem path (e : Enough s F.n t) :
    (lowerFile F t).Path s ↔ F.Path s := by
  rw [File.Path,File.Path,full e]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro a
  change F.line.Word s at a
  apply exists_congr
  intro p
  exact and_congr (fits e a) (enough_profit e)

theorem ordered (e : Enough s F.n t) :
    Pledge.fixedPath s (lowerFile F t) ↔ Pledge.fixedPath s F := by
  rw [Pledge.fixedPath,Pledge.fixedPath,full e]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro a
  change F.line.Word s at a
  apply exists_congr
  intro p
  rw [exists_and_right,exists_and_right]
  exact and_congr (fixed e a) (enough_profit e)

end
end Twin.Binary
