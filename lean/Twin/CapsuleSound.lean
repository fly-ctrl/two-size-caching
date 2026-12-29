import Twin.CapsuleRead

namespace Twin.Capsule
open Finset Row

variable {s : Spec} {v : ℕ} {V U : Panel v} {B : Block s (Cols v)}

theorem initial_row (p : (((head s v).seq B).out 0).N.Pick)
    (h : (((head s v).seq B).out 0).N.Packed p (capacity s v) 0
      ((head s v).seq B).duration) :
    ∃ W, B.Run (capacity s v) (start s v) W := by
  let A := head s v
  have a : ((A.out 0).N.plus (B.out (0+A.duration)).N).Packed p
      (capacity s v) 0 (0+A.duration+B.duration) := by
    rw [show 0+A.duration+B.duration=A.duration+B.duration by omega]
    exact h
  obtain ⟨x,y,z⟩ := (Net.packed_plus (A.good 0) (B.good _) (A.moves 0) (B.moves _) p).mp a
  have b := (show Plain.state s false (capacity s v) (first v)
      ((Plain.set s false false (first v) 0).row (p ∘ Sum.inl)) from by
    have r : (head s v).Run (capacity s v) (start s v)
        ((Plain.set s false false (first v) 0).row (p ∘ Sum.inl)) := by
      refine ⟨0,_,x,?_,Plain.stops _ _ _ _ _ _⟩
      intro i
      refine (Plain.starts _ _ _ _ _ _ _ (.inl rfl)).trans_le ?_
      apply sum_le_sum
      intro j _
      split
      · exact Plain.upper s false false (first v) 0 (p ∘ Sum.inl) j
      exact le_rfl
    exact (Plain.read r).1)
  have u : (Plain.set s false false (first v) 0).row (p ∘ Sum.inl)=start s v :=
    Plain.pinned b (grid_sum s (v:=v) (fun _ => true) 0)
  obtain ⟨W,d⟩ := B.close _ (p ∘ Sum.inr)
  refine ⟨W,_,_,y,?_,d⟩
  intro i
  rw [← u]
  exact (z i).trans_eq (Plain.stops s false false (first v) 0 (p ∘ Sum.inl) _)

theorem squeeze (g : (tail s v).Run (capacity s v) V U) : descent V (stop s v) := by
  obtain ⟨W,a,b⟩ := g.split
  have m := Plain.read a
  have t := Plain.read b
  have e : U=stop s v := Plain.pinned t.1 (grid_sum s (v:=v) (fun _ => false) 2)
  subst U
  exact fun i _ => (t.2 i (.inl rfl)).trans (m.2 i (.inl rfl))

theorem sound {F : Formula v} {p : ((circuit s F).out 0).N.Pick}
    (h : ((circuit s F).out 0).N.Packed p (capacity s v) 0 (circuit s F).duration) :
    ∃ x,F.sat x := by
  obtain ⟨U,a⟩ := initial_row (B:=line s false F.neg (line s true F.pos (tail s v))) p h
  have i := grid_ok s (v:=v) (fun _ => true) 0
  obtain ⟨X,b,c⟩ := section_read (full.core i) a
  obtain ⟨Y,d,e⟩ := section_read b.ends.1 c
  have r := b.ends.2
  have q := d.ends.2
  have l := squeeze e
  have u : fixed s (start s v) := grid_fixed _ _ _
  have w : fixed s (stop s v) := grid_fixed _ _ _
  have f := r.fix (q.trans l) u w
  have j := q.fix l f w
  exact ⟨value s X,b.tells u f (fun _ g => value_neg (.refl _) g),
    d.tells f j (fun _ g => value_pos (.refl _) g)⟩

end Twin.Capsule
