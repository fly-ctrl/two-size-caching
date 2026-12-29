import Twin.RelaySort

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

open Pier
variable {I : Type} [Fintype I] (V : Views I) {s : Spec}

theorem ordered (h : V.raw.Word s) :
    (storeOrder V).mergeSort (fun i j => decide (i≤j))=reference V := by
  symm
  have p := increasing V h
  apply List.Perm.eq_of_pairwise' (r:=(· ≤ ·)) (p.imp le_of_lt) (List.pairwise_mergeSort' _ _)
  apply List.Perm.trans _ (List.mergeSort_perm _ _).symm
  apply List.Subperm.perm_of_length_le
  · apply List.subperm_of_subset p.nodup
    intro i e
    rcases List.mem_append.mp e with g|g
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp g
      exact stored V h j false
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp g
    exact stored V h j true
  simp [storeOrder,stream_eq V h,reference,Line.length,Nat.mul_two]

def endpoints :=
  let k := Line.length I
  ((storeOrder V).mergeSort (fun i j => decide (i≤j))).map (· % k)
def requests := (stream V).map (fun e => V.num.code e.1)

theorem endpoints_eq (h : V.raw.Word s) :
    endpoints V=(catalog V.num V.raw).trace := by
  rw [endpoints,ordered V h,reference,List.map_append,List.map_ofFn,List.map_ofFn]
  simp only [Function.comp_def,tagAt,Nat.mul_add_mod',Nat.mod_eq_of_lt (h.bound _)]
  rfl

def sizes := V.num.list V.d

theorem requests_eq (h : V.raw.Word s) :
    Wire.mk (sizes V) (requests V) = Wire.encode h.input V.num := by
  rw [requests,stream_eq V h,List.map_ofFn,sizes,Number.list_eq]
  rfl

theorem flow_eq (h : V.raw.Word s) :
    Wire.mk (sizes V) (endpoints V) = catalog V.num V.raw := by
  rw [endpoints_eq V h,sizes,Number.list_eq]
  rfl

end
end Twin.Relay
