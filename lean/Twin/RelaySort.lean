import Twin.RelayEnd

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

open Pier
variable {I : Type} [Fintype I] (V : Views I) {s : Spec}

def priority :=
  let d := Fintype.card (I × Bool)
  fun e => V.tag e*d + V.num.events.code e

def stream := CachedKey.sorted (priority V) (Rank.key_inj V.tag V.num.events)

theorem stream_eq (h : V.raw.Word s) : stream V=List.ofFn h.slot.symm := by
  change CachedKey.sorted (Rank.key V.tag V.num.events) (Rank.key_inj _ _)=_
  rw [CachedKey.sorted_eq]
  exact order_eq _ _ _ (fun _ _ e => Rank.mono _ _ e)

def serial (d : Number I) :=
  let n := Fintype.card I
  let w := Line.length I
  fun j : (I × Bool) × ℕ => ((if j.1.2 then n else 0)+d.code j.1.1)*w + j.2

def storeOrder := (stream V).zipIdx.map (serial V.num)

def tagAt (b : Bool) (i : Fin (Fintype.card I)) :=
  ((if b then Fintype.card I else 0)+i.val)*Line.length I +
    V.raw.atTime (V.num.bij.symm i,b)

def reference := List.ofFn (tagAt V false) ++ List.ofFn (tagAt V true)

theorem stored (h : V.raw.Word s) (i : Fin (Fintype.card I)) (b : Bool) :
    tagAt V b i ∈ storeOrder V := by
  let e := (V.num.bij.symm i,b)
  have c : V.num.code e.1=i.val := congrArg Fin.val (V.num.bij.apply_symm_apply i)
  refine List.mem_map.mpr ⟨(e,V.raw.atTime e),?_,?_⟩
  · rw [stream_eq V h]
    have q : V.raw.atTime e<(List.ofFn h.slot.symm).zipIdx.length := by
      rw [List.length_zipIdx,List.length_ofFn]
      exact h.bound e
    have r := List.getElem_mem q
    rw [List.getElem_zipIdx,Nat.zero_add,List.getElem_ofFn] at r
    change (h.slot.symm (h.slot e),V.raw.atTime e) ∈ _ at r
    rw [Equiv.symm_apply_apply] at r
    exact r
  change ((if b then Fintype.card I else 0)+V.num.code e.1)*Line.length I + V.raw.atTime e = _
  rw [c]
  rfl

theorem increasing (h : V.raw.Word s) : (reference V).Pairwise (· < ·) := by
  have a (b : Bool) : (List.ofFn (tagAt V b)).Pairwise (· < ·) :=
    List.pairwise_ofFn.mpr (fun _ _ e => Rank.radix (Nat.add_lt_add_left e _) (h.bound _))
  refine List.pairwise_append.mpr ⟨a _,a _,?_⟩
  intro x e y g
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp e
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp g
  exact Rank.radix (by simp only [Bool.false_eq_true,↓reduceIte];omega) (h.bound _)

end
end Twin.Relay
