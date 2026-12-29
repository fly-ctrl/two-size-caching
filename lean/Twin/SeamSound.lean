import Twin.SeamCeiling

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {s : Spec} {v : ℕ} {V U : Panel v} {F : Formula v}

theorem decode (a : begins F) (h : firstState s V) (m : pre V 1<2*s.L)
    (p : (suffix s F).Run (capacity s v) V U) :
    ∃ x,F.sat x ∧ off x := by
  obtain ⟨e,es,d,t⟩ := a
  unfold suffix at p
  rw [d,line] at p
  obtain ⟨W,q,g⟩ := p.split
  have j := read_clause (general h) q
  obtain ⟨X,b,c⟩ := section_read j.ends.1 g
  obtain ⟨Y,i,l⟩ := section_read b.ends.1 c
  have r := b.ends.2
  have o := i.ends.2
  have z := squeeze l
  have u := correct h m j (r.trans (o.trans z))
  have w : fixed s (stop s v) := grid_fixed _ _ _
  have f := r.fix (o.trans z) u w
  have k := o.fix z f w
  have flag : off (value s X) := by
    intro v' y
    apply decide_eq_false
    rw [high,y]
    change ¬ _≤pre X 1
    have a := (j.ends.2.trans r) 1 (by omega)
    omega
  refine ⟨value s X,⟨?_,i.tells f k (fun _ a => value_pos (.refl _) a)⟩,flag⟩
  intro f' hf
  rw [d] at hf
  rcases List.mem_cons.mp hf with rfl|q'
  · exact ⟨0,flag _ t⟩
  exact b.tells u f (fun _ a => value_neg (.refl _) a) f' q'

abbrev chosen (s : Spec) (F : Formula v) := ((body s F).out 0).N.Pick

theorem initial {p : chosen s F} (a : ((body s F).out 0).N.Packed p
    (capacity s v) 0 (body s F).duration) :
    ∃ W U,firstState s W ∧ (suffix s F).Run (capacity s v) W U ∧
      ((body s F).out 0).N.starts p 0 1=pre W 1 := by
  let A := openSlab s v
  let B := suffix s F
  have d : ((A.out 0).N.plus (B.out (0+A.duration)).N).Packed p
      (capacity s v) 0 (0+A.duration+B.duration) := by
    rw [show 0+A.duration+B.duration=A.duration+B.duration by omega]
    exact a
  obtain ⟨x,y,z⟩ := (Net.packed_plus (A.good 0) (B.good _) (A.moves 0) (B.moves _) p).mp d
  obtain ⟨U,e⟩ := B.close _ (p ∘ Sum.inr)
  let H := Plain.set s false false (raised v) 0
  let w := H.row (p ∘ Sum.inl)
  have b : A.Run (capacity s v) (fun i => raised v i*s.L) w := by
    refine ⟨0,_,x,?_,Plain.stops _ _ _ _ _ _⟩
    intro i
    refine (Plain.starts _ _ _ _ _ _ _ (.inl rfl)).trans_le ?_
    apply sum_le_sum
    intro j _
    split
    · exact Plain.upper s false false (raised v) 0 (p ∘ Sum.inl) j
    exact le_rfl
  refine ⟨w,U,(Plain.read b).1,⟨_,_,y,?_,e⟩,?_⟩
  · exact fun i => (z i).trans_eq (Plain.stops s false false (raised v) 0 (p ∘ Sum.inl) _)
  refine (Net.starts_plus (N:=(A.out 0).N) (M:=(B.out (0+A.duration)).N) p 0 1).trans ?_
  exact (congrArg (fun u => _ + u) ((B.good _).noStart (p ∘ Sum.inr) 0 1
    (.inl (A.moves 0)))).trans ((add_zero _).trans
      (Plain.starts s false false (raised v) 0 (p ∘ Sum.inl) 1 (.inl rfl)))

theorem locked (a : begins F) {p : chosen s F}
    (d : ((body s F).out 0).N.Packed p (capacity s v) 0 (body s F).duration)
    (e : ((body s F).out 0).N.starts p 0 1<2*s.L) : ∃ x,F.sat x ∧ off x := by
  obtain ⟨W,U,f,g,i⟩ := initial d
  exact decode a f (i ▸ e) g

end
end Twin.Seam
