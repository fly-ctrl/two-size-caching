import Twin.BinaryFinal

namespace Twin.Binary
open Finset Poly
section

def fieldBits (n : ℕ) : Data :=
  List.ofFn fun i : Fin (n.log2+1) => n.testBit i.val

def out (v : List ℕ) := v.flatMap fieldBits
def fastWrite (v : List ℕ) := pack (lengths v) ++ out v

theorem field_width (n : ℕ) : (fieldBits n).length=n.log2+1 := List.length_ofFn

theorem right_width (v : List ℕ) : (out v).length=(pack (lengths v)).length := by
  induction v with
  | nil => rfl
  | cons n v h =>
    rw [show out (n::v)=fieldBits n ++ out v from rfl,List.length_append,h,field_width]
    rw [show lengths (n::v)=n.log2::lengths v from rfl,pack,block,
      List.length_append,List.length_replicate,List.length_cons]
    omega

theorem reading (l : List ℕ) (i j : ℕ) (f : i<l.length) (p : j≤cell (lengths l) i) :
    flag (out l) (span (lengths l) i+j) ↔ (cell l i).testBit j=true := by
  induction l generalizing i with
  | nil => simp at f
  | cons n l u =>
    rw [show out (n::l)=fieldBits n ++ out l from rfl]
    cases i with
    | zero =>
      change j≤n.log2 at p
      have e : j<(fieldBits n).length := by rw [field_width];omega
      rw [span_zero,zero_add]
      simp only [flag,List.getD_eq_getElem?_getD,List.getElem?_append_left e]
      exact (flag_fn (n:=n.log2+1) (b:=n.testBit) (v:=fun k => n.testBit k.val)
        (i:=j) (fun _ => rfl)).trans (and_iff_right (show j<n.log2+1 by omega))
    | succ i =>
      rw [List.length_cons] at f
      have a := u i (by omega) p
      rw [show lengths (n::l)=n.log2::lengths l from rfl,span_cons,add_assoc]
      rw [← field_width]
      simp only [flag,List.getD_eq_getElem?_getD,List.getElem?_append_right
        (Nat.le_add_right (fieldBits n).length _),Nat.add_sub_cancel_left]
      exact a

theorem which (v : List ℕ) (k : ℕ) (h : k<(pack (lengths v)).length) :
    ∃ i j, i<v.length ∧ j≤cell (lengths v) i ∧ span (lengths v) i+j=k := by
  induction v generalizing k with
  | nil => simp [lengths,pack] at h
  | cons n v g =>
    rw [show lengths (n::v)=n.log2::lengths v from rfl,pack,block,List.length_append,
      List.length_replicate,List.length_cons] at h
    by_cases p : k≤n.log2
    · exact ⟨0,k,by simp,p,by simp [span_zero]⟩
    obtain ⟨i,j,f,u,c⟩ := g (k-(n.log2+1)) (by omega)
    refine ⟨i+1,j,Nat.succ_lt_succ f,u,?_⟩
    rw [show lengths (n::v)=n.log2::lengths v from rfl,span_cons]
    omega

theorem same_write (v : List ℕ) : fastWrite v = write v := by
  unfold fastWrite write
  apply congrArg (pack (lengths v) ++ ·)
  apply List.ext_getElem ((right_width v).trans (sizes v).symm)
  intro k h g
  obtain ⟨i,j,f,p,rfl⟩ := which v k (by rwa [← right_width])
  have e := (reading v i j f p).trans (digit v i j f p).symm
  simp only [flag,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,
    List.getElem?_eq_getElem g,Option.getD_some] at e
  exact Bool.eq_iff_iff.mpr e

end
end Twin.Binary
