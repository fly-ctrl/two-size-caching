import Twin.Emit

/-! Compute the compulsory-service instance by a single pass over the serialized word. -/
namespace Twin.Wire
open Line

def triples (q : List ℕ) (z : ℕ) :=
  (q.zipIdx.map fun e => [e.1,z+e.2,z+e.2]).flatten

def expand (w : Wire) (s : Spec) : Wire :=
  ⟨w.sizes ++ List.replicate w.trace.length s.b,triples w.trace w.sizes.length⟩

theorem triples_ofFn {n : ℕ} (q : Fin n → ℕ) (z : ℕ) :
    triples (List.ofFn q) z =
      (List.ofFn fun t => [q t,z+t.val,z+t.val]).flatten := by
  unfold triples
  congr 1
  apply List.ext_getElem
  · simp
  · intro i a b
    simp [List.getElem_zipIdx]

theorem separately {n m k : ℕ} (h : k = n + m) (f : Fin k → ℕ) :
    List.ofFn f =
    (List.ofFn fun i : Fin n => f ⟨i.val,by omega⟩) ++
    (List.ofFn fun j : Fin m => f ⟨n+j.val,by omega⟩) := by
  subst k
  rw [List.ofFn_add]
  rfl

theorem blocks {n k : ℕ} (h : k = 3*n) (f : Fin k → ℕ) :
    List.ofFn f =
    (List.ofFn fun i : Fin n => [f ⟨3*i.val,by omega⟩, f ⟨3*i.val+1,by omega⟩,
      f ⟨3*i.val+2,by omega⟩]).flatten := by
  have p : k = n*3 := h.trans (Nat.mul_comm _ _)
  subst p
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  simp only [List.ofFn_succ,List.ofFn_zero]
  simp only [Fin.val_zero, Fin.val_succ, Nat.zero_add, Nat.add_zero, Nat.mul_comm]

variable {I : Type} [Fintype I] {L : Line I} {s : Spec}
variable (c : Number I)

def more := c.sum (Number.fin (length I))

theorem more_size (a : L.Word s) :
    (encode a.expanded.input (more c)).sizes =
    (encode a.input c).sizes ++ List.replicate (length I) s.b := by
  have n : Fintype.card (More I) = Fintype.card I + length I := by
    rw [Fintype.card_sum, Fintype.card_fin]
  let d := more c
  let f := fun j => a.expanded.input.size (d.bij.symm j)
  change List.ofFn f = List.ofFn (fun j => a.input.size (c.bij.symm j)) ++ _
  rw [separately n,← List.ofFn_const]
  congr 1
  · apply congrArg List.ofFn
    funext i
    have v : (⟨i.val,by omega⟩ : Fin (Fintype.card (More I))) =
        d.bij (.inl (c.bij.symm i)) := by
      apply Fin.ext
      change i.val = (c.bij (c.bij.symm i)).val
      rw [Equiv.apply_symm_apply]
    dsimp only [f]
    rw [v,Equiv.symm_apply_apply]
    rfl
  · apply congrArg List.ofFn
    funext i
    have v : (⟨Fintype.card I + i.val,by omega⟩ : Fin (Fintype.card (More I))) =
        d.bij (.inr i) := rfl
    dsimp only [f]
    rw [v,Equiv.symm_apply_apply]
    rfl

theorem more_trace (a : L.Word s) :
    (encode a.expanded.input (more c)).trace =
    triples (encode a.input c).trace (Fintype.card I) := by
  let d := more c
  let f := fun t => d.code (a.expanded.req t)
  change List.ofFn f = triples (List.ofFn (fun t => c.code (a.req t))) _
  rw [blocks (more_length I), triples_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext t
  have ht := more_length I
  have h0 : a.expanded.req ⟨3*t.val,by omega⟩ = Sum.inl (a.req t) := by
    obtain ⟨⟨j,b⟩,rfl⟩ := a.slot.surjective t
    have g : (⟨3*(a.slot (j,b)).val,by omega⟩ : Fin (length (More I))) =
        a.expanded.slot (.inl j,b) := rfl
    rw [g,a.expanded.req_slot,a.req_slot]
  have h1 : a.expanded.req ⟨3*t.val+1,by omega⟩ = Sum.inr t :=
    a.expanded.req_slot (.inr t) false
  have h2 : a.expanded.req ⟨3*t.val+2,by omega⟩ = Sum.inr t :=
    a.expanded.req_slot (.inr t) true
  dsimp only [f]
  rw [h0,h1,h2]
  rfl

theorem ext {u v : Wire} (a : u.sizes = v.sizes) (b : u.trace = v.trace) : u = v := by
  cases u
  cases v
  simp_all

theorem expand_eq (a : L.Word s) :
    (encode a.input c).expand s = encode a.expanded.input (more c) := by
  apply Wire.ext
  · change _ ++ _ = _
    rw [more_size c a]
    simp [encode]
  · rw [more_trace c a]
    simp [expand,encode]

end Twin.Wire
