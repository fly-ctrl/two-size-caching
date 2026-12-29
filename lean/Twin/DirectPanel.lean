import Twin.DirectClock

namespace Twin.Direct
open Finset

open Clock
variable {I : Type} [Fintype I] {T : Trace I} {k v : ℕ}
structure Panel (T : Trace I) (k v : ℕ) where
  atId : Slot k → I
  starts : ∀ j,T.stamp (atId j,false)=mark k v (openAt j)
  stops : ∀ j,T.stamp (atId j,true)=mark k v (closeAt j)

namespace Panel
variable (P : Panel T k v) {p : I → Bool} {d : I → Slot k}

def full (p : I → Bool) := ∀ j,p (P.atId j)=true

theorem cross (g : check T.line p d) {i j : Slot k} (q : p (P.atId i)=true)
    (n : i≠j) : d (P.atId i)≠d (P.atId j) := by
  rcases lt_or_gt_of_ne n with a|a
  · apply T.sees g q false
    · rw [P.starts,P.starts]
      exact Nat.add_lt_add_left (opens a) _
    · rw [P.starts,P.stops]
      exact Nat.add_lt_add_left (live _ _) _
  apply T.sees g q true
  · rw [P.starts,P.stops]
    exact Nat.add_lt_add_left (live _ _) _
  · rw [P.stops,P.stops]
    exact Nat.add_lt_add_left (closes a) _

theorem perm (g : check T.line p d) (a : P.full p) :
    Function.Bijective (fun j => d (P.atId j)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i _ h => by_contra fun n => P.cross g (a i) n h,rfl⟩

theorem force (g : check T.line p d) (a : P.full p) {i b u}
    (q : T.stamp (i,b)=mark k v (hole k u)) : d i = d (P.atId (absent k u)) := by
  obtain ⟨j,e⟩ := (P.perm g a).surjective (d i)
  change d (P.atId j)=_ at e
  have eq : j=absent k u := by
    by_contra n
    obtain ⟨l,r⟩ := through j u n
    apply T.sees g (a j) b (j:=i) _ _ e
    · rw [P.starts,q]
      exact Nat.add_lt_add_left l _
    rw [P.stops,q]
    exact Nat.add_lt_add_left r _
  exact e.symm.trans (by rw [eq])

theorem diff (g : check T.line p d) (a : P.full p) :
    d (P.atId (absent k false))≠d (P.atId (absent k true)) :=
  P.cross g (a _) (by
    intro h
    have w := congrArg Fin.val h
    simp [absent,tail,head] at w)
end Panel

end Twin.Direct
