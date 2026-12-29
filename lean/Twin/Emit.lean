import Twin.Wire

/-!
A fast serializer sorts once by the endpoint key. The slower rank definition
is kept as a specification. Output contains only sizes and integer requests.
-/
namespace Twin

variable {I : Type} [Fintype I] {m : ℕ}

theorem order_eq (f : I → ℕ) (inj : Function.Injective f) (e : I ≃ Fin m)
    (lt : ∀ i j, f i < f j → e i < e j) :
    orderBy f inj Finset.univ = List.ofFn e.symm := by
  let _ : LinearOrder I := LinearOrder.lift' f inj
  have h : ∀ a ∈ (Finset.univ : Finset I), ∀ b ∈ (Finset.univ : Finset I),
      a ≤ b ↔ e.toEmbedding a ≤ e.toEmbedding b := by
    intro a _ b _
    change f a ≤ f b ↔ e a ≤ e b
    constructor
    · intro g
      rcases g.eq_or_lt with g|g
      · rw [inj g]
      exact (lt _ _ g).le
    · intro g
      exact le_of_not_gt fun l => (not_lt_of_ge g) (lt b a l)
  have c := Finset.map_sort e.toEmbedding Finset.univ (· ≤ ·) (· ≤ ·) h
  rw [Finset.map_univ_equiv,Fin.sort_univ] at c
  rw [List.ofFn_eq_map,← c,List.map_map]
  change _ = List.map (fun x => e.symm (e x)) _
  simp only [Equiv.symm_apply_apply]
  exact (List.map_id _).symm

/-- Store each sorting key next to its object before comparing it. -/
structure CachedKey (p : I → ℕ) where
  value : ℕ
  obj : I
  spec : value = p obj

namespace CachedKey
variable (p : I → ℕ) (u : Function.Injective p)

def tabulate : I ↪ CachedKey p where
  toFun := fun i => ⟨p i,i,rfl⟩
  inj' := fun _ _ e => congrArg obj e

omit [Fintype I] in
include u in
theorem distinct : Function.Injective (@value I p) := by
  rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩ e
  have h := u (show p i = p j from e)
  subst j
  rfl

def sorted (u : Function.Injective p) :=
  (orderBy (@value I p) (distinct p u) (Finset.univ.map (tabulate p))).map obj

theorem sorted_eq : sorted p u = orderBy p u Finset.univ := by
  let _ : LinearOrder I := LinearOrder.lift' p u
  let _ : LinearOrder (CachedKey p) := LinearOrder.lift' value (distinct p u)
  have h : (orderBy p u Finset.univ).map (tabulate p) =
      orderBy (@value I p) (distinct p u) (Finset.univ.map (tabulate p)) :=
    Finset.map_sort (tabulate p) _ (· ≤ ·) (· ≤ ·) (fun _ _ _ _ => Iff.rfl)
  rw [sorted,← h,List.map_map]
  exact List.map_id _

end CachedKey

def Number.list (c : Number I) (f : I → ℕ) :=
  (CachedKey.sorted c.code c.unique).map f

theorem Number.list_eq (c : Number I) (f : I → ℕ) :
    c.list f = List.ofFn (fun j => f (c.bij.symm j)) := by
  rw [Number.list,CachedKey.sorted_eq,order_eq c.code c.unique c.bij (fun _ _ h => h),List.map_ofFn]
  rfl

namespace Net

variable (N : Net) (w : ℕ)

def emit : Wire :=
  ⟨N.num.list (fun i => (N.job i).d),
    (CachedKey.sorted (Rank.key (N.tag w) N.num.events) (Rank.key_inj (N.tag w) N.num.events)).map (fun e => N.num.code e.1)⟩

variable {N w} {s : Spec} {T : ℕ}

theorem Good.emit_eq (a : N.Good s w 0 T) :
    N.emit w = Wire.encode a.word.input N.num := by
  have h : ∀ i j, Rank.key (N.tag w) N.num.events i <
      Rank.key (N.tag w) N.num.events j → a.word.slot i < a.word.slot j :=
    fun _ _ g => Rank.mono _ _ g
  rw [emit,Number.list_eq,CachedKey.sorted_eq,order_eq _ _ a.word.slot h,List.map_ofFn]
  rfl

end Net
end Twin
