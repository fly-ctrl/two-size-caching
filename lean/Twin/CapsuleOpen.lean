import Twin.CapsuleKey

namespace Twin.Capsule
open Finset Row

namespace CNF
variable {v : ℕ} (G : Source v)

def raiseBit (x : Bits v) (j : Fin (mass G)) : Bool :=
  if h : j.val<v then x ⟨j.val,h⟩ else
    if k : j.val>v then
      let i : Fin G.length := ⟨j.val-(v+1),by have := j.isLt;unfold mass at *;omega⟩
      decide (x (G.get i 2).1=(G.get i 2).2)
    else false

theorem shift_up (x : Bits v) (l : Lit v) :
    holds (raiseBit G x) (shift G l) ↔ holds x l := by
  simp [holds,shift,old,raiseBit]

theorem aux_bit (x : Bits v) (i : Fin G.length) :
    raiseBit G x (extra G i)=true ↔ holds x (G.get i 2) := by
  have a : ¬(extra G i).val<v := by simp [extra];omega
  have b : (extra G i).val>v := by simp [extra];omega
  rw [raiseBit,dif_neg a,dif_pos b]
  have g : (extra G i).val-(v+1)=i.val := by simp [extra]
  dsimp only
  rw [show (⟨_,_⟩ : Fin G.length)=i from Fin.ext g,decide_eq_true_eq]
  rfl

theorem turned {x} (h : sat G x) : sat (key G) (raiseBit G x) := by
  rw [key_iff]
  constructor
  · simp [raiseBit,flag]
  intro i
  have a := (test3 x (G.get i)).mp (h _ (List.get_mem G i))
  rw [fst,snd,row_iff,row_iff,shift_up,shift_up,shift_up]
  refine ⟨a.imp_right (fun e => e.imp_right ((aux_bit G x i).mpr)),?_⟩
  cases r : raiseBit G x (extra G i)
  · exact .inl r
  exact .inr (.inl ((aux_bit G x i).mp r))

theorem strip {y} (h : sat (key G) y) : sat G (y ∘ old G) := by
  obtain ⟨l,r⟩ := (key_iff G y).mp h
  intro c b
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp b
  obtain ⟨x,z⟩ := r i
  rw [fst,row_iff] at x
  rw [snd,row_iff] at z
  rw [test3]
  rcases x with x|x|x
  · exact .inl x
  · exact .inr (.inl x)
  rcases z with z|z|z
  · exact (Bool.false_ne_true (z.symm.trans x)).elim
  · exact .inr (.inr z)
  exact (Bool.false_ne_true (l.symm.trans z)).elim

def build : Formula (2*mass G) := double (key G)

theorem original : (∃ x,sat G x) ↔ ∃ y,(build G).sat y :=
  (show (∃ x,sat G x) ↔ ∃ y, sat (key G) y from
    ⟨fun ⟨_,h⟩ => ⟨_,turned G h⟩,fun ⟨_,h⟩ => ⟨_,strip G h⟩⟩).trans (reduction _)
end CNF

end Twin.Capsule
