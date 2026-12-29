import Twin.PledgeFinal

namespace Twin.Binary
open Finset Poly Poly.Counter
section

/-!
The first half describes field lengths. A field of width d+1 is
d zero bits followed by a one. The second half holds the unsigned
little-endian payloads of those widths. Leading zero padding is valid.
-/
def lengths (v : List ℕ) := v.map Nat.log2

def digits (v : List ℕ) : Data :=
  let l := lengths v
  let h := pack l
  List.ofFn fun i : Fin h.length =>
    let k := ones h i.val
    (cell v k).testBit (i.val - span l k)

def write (v : List ℕ) : Data := pack (lengths v) ++ digits v

def left (x : Data) := x.take (x.length/2)
def right (x : Data) := x.drop (x.length/2)
def shape (x : Data) := x.length%2=0 ∧ pack (unpack (left x))=left x

def readAt (l : List ℕ) (x : Data) (i : ℕ) :=
  ∑ j : Fin (cell l i+1), if flag x (span l i+j.val) then 2^j.val else 0

def numbers (l : List ℕ) (x : Data) :=
  List.ofFn fun i : Fin l.length => readAt l x i.val

def parse (x : Data) := numbers (unpack (left x)) (right x)
def expand (x : Data) := pack (parse x)

theorem sizes (v : List ℕ) : (digits v).length=(pack (lengths v)).length := by
  simp [digits]

theorem halves (v : List ℕ) :
    left (write v)=pack (lengths v) ∧ right (write v)=digits v ∧ shape (write v) := by
  have k : (write v).length%2=0 := by rw [write,List.length_append,sizes];omega
  have h : (write v).length/2=(pack (lengths v)).length := by
    rw [write,List.length_append,sizes]
    omega
  have l : left (write v)=pack (lengths v) := by rw [left,h,write,List.take_left]
  exact ⟨l,by rw [right,h,write,List.drop_left],k,by rw [l,unpack_pack]⟩

theorem exact_size (v : List ℕ) :
    (write v).length=2*∑ n ∈ (univ : Finset (Fin v.length)),((v.get n).log2+1) := by
  rw [write,List.length_append,sizes,pack_len,two_mul]
  congr 1 <;> {
    induction v with
    | nil => simp [lengths,span_zero]
    | cons a v h =>
      rw [show lengths (a::v)=a.log2::lengths v from rfl,List.length_cons,span_cons,h]
      simp [Fin.sum_univ_succ]
  }

end
end Twin.Binary
