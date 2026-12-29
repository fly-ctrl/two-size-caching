import Twin.PaceBitTape

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace Desk

namespace Seed
variable (x : Seed)
def group (p : ℕ) := p/x.h
def mask (p : ℕ) := 2^(p%x.h)
def slice (w : Tape) (i : ℕ) : Tape := fun j => w (addr x.h i j)
def word (w : Tape) (i : ℕ) := integer (x.slice w i) x.h
def replace (m z : ℕ) (b : Bool) := z + m*b.toNat - m*(z/m%2)

theorem mask_lt (p : ℕ) : x.mask p<x.cap :=
  Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ x.wide)
theorem g_lt {p : ℕ} : x.group p<x.K ↔ p<x.K*x.h :=
  Nat.div_lt_iff_lt_mul x.wide
theorem fits (w : Tape) (i : ℕ) : x.word w i<x.cap := small_word _ _
theorem clear (i : ℕ) : x.word (fun _ => false) i=0 := blank x.h

theorem read (p : ℕ) (w : Tape) :
    x.word w (x.group p) / x.mask p % 2=(w p).toNat := by
  rw [mask,word,read_word _ (Nat.mod_lt _ x.wide),slice,group,recover]

theorem untouched {i p : ℕ} (h : i≠x.group p) (w : Tape) (b : Bool) :
    x.word (mark w p b) i=x.word w i := by
  unfold word integer
  apply sum_congr rfl
  intro j e
  have n : addr x.h i j≠p := fun a => h (((split_addr (mem_range.mp e)).mp a).1)
  simp [slice,mark,n]

theorem write (p : ℕ) (w : Tape) (b : Bool) :
    x.word (mark w p b) (x.group p)=
      replace (x.mask p) (x.word w (x.group p)) b := by
  rw [replace,x.read]
  have e := Nat.mod_lt p x.wide
  have v := change_word (x.slice w (x.group p)) e b
  have m : x.slice w (x.group p) (p%x.h)=w p := by
    rw [slice,group,recover]
  rw [m] at v
  have u : x.word (mark w p b) (x.group p) =
      integer (mark (x.slice w (x.group p)) (p%x.h) b) x.h := by
    unfold word integer
    apply sum_congr rfl
    intro j t
    have a := split_addr (i:=x.group p) (p:=p) (mem_range.mp t)
    simp only [group] at a
    simp only [slice,mark,group,a,true_and]
  rw [u,word,mask,←v,Nat.add_sub_cancel]
end Seed

end Desk

end
end Twin.Pace
