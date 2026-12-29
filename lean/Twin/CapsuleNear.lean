import Twin.CapsuleOpen

namespace Twin.Capsule
open Finset Row

namespace CNF
variable {v : ℕ} (G : Source v)

def guess : Bits (2*mass G) := fill (fun _ => true)

theorem ok_rest : sat (rest G) (fun _ => true) := by
  rw [rest_iff]
  exact fun i => ⟨⟨2,rfl⟩,⟨2,rfl⟩⟩

theorem near : (build G).loss (guess G)=1 := by
  have a := clean (fill_both (v:=mass G) (fun _ => true) false)
  have b := clean (fill_both (v:=mass G) (fun _ => true) true)
  have c : losses true (guess G) ((rest G).map fun r => pair ∘ r)=0 := by
    apply clean
    intro e m
    obtain ⟨r,d,rfl⟩ := List.mem_map.mp m
    exact (reflect _ _).mpr (ok_rest G r d)
  have z : penalty true (guess G) (pair ∘ lock G)=1 := by
    apply if_neg
    rw [guess,reflect]
    rintro ⟨_,h⟩
    exact Bool.false_ne_true h.symm
  have t : (build G).pos=edges (mass G) ++ (pair ∘ lock G)::((rest G).map fun r => pair ∘ r) :=
    rfl
  unfold Formula.loss
  rw [t]
  have n : losses false (guess G) (build G).neg=0 := a
  rw [n,zero_add]
  unfold losses
  rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons,z]
  change losses true (guess G) (edges (mass G))+(1+losses true (guess G) _)=_
  have u : losses true (guess G) (edges (mass G))=0 := b
  rw [u,c]

theorem clause_count : (build G).clauses=2*mass G+2*G.length+1 := by
  have h (l : List (Fin G.length)) :
      (l.flatMap fun i => [fst G i,snd G i]).length=2*l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp [ih]
      omega
  simp [Formula.clauses,build,double,edges,key,rest,h]
  omega

theorem promise (s : Spec) :
    let F := build G
    let A := circuit s F
    let K := capacity s (2*mass G)
    let Z := target s F
    let D := budget s F
    A.valid.input.Twice s ∧ A.valid.input.len=2*jobs s F ∧
    A.realize K Z 1 ∧
    (∀ b,A.valid.input.Static s b K (D+s.ca)) ∧
    ((∃ x,sat G x) ↔ A.path.PathYes s K Z) ∧
    (∀ b,((∃ x,sat G x) ↔ A.valid.input.CacheYes s b K D) ∧
       ((∃ x,sat G x) ↔ A.valid.input.Static s b K D)) := by
  obtain ⟨a,b,c,d,e⟩ := complete s (build G)
  have h := e (guess G)
  rw [near] at h
  have d' := h.static
  rw [one_mul] at d'
  exact ⟨a,b,h,d',(original G).trans c,
    fun i => ⟨(original G).trans (d i).1,(original G).trans (d i).2⟩⟩
end CNF

end Twin.Capsule
