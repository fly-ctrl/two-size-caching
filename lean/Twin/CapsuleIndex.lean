import Twin.CapsuleDrop

namespace Twin.Capsule
open Finset Row

abbrev Cols (v : ℕ) := 2*v+3
abbrev Panel (v : ℕ) := Row (Cols v)
abbrev Bits (v : ℕ) := Fin v → Bool
abbrev Triple (v : ℕ) := Fin 3 → Fin v

structure Formula (v : ℕ) where
  neg : List (Triple v)
  pos : List (Triple v)

def capacity (s : Spec) (v : ℕ) := (3*v+4)*s.L
variable {v : ℕ}

def hit (σ : Bool) (x : Bits v) (e : Triple v) := ∃ j,x (e j)=σ

def Formula.sat (F : Formula v) (x : Bits v) :=
  (∀ e∈F.neg, hit false x e) ∧ ∀ e∈F.pos, hit true x e

def side (i : Fin v) (σ : Bool) : Fin (Cols v) :=
  ⟨2*i.val+(if σ then 1 else 0),by unfold Cols;split <;> omega⟩
def tag (v : ℕ) (j : Fin 3) : Fin (Cols v) := ⟨2*v+j.val,by unfold Cols;omega⟩

theorem side_lt (i : Fin v) (σ : Bool) (j) : side i σ < tag v j := by
  simp only [side,tag,Fin.lt_def]
  split <;> omega

def weight (x : Bits v) (p : Fin 3) : Panel v := fun i =>
  if h : i.val/2<v then
    if x ⟨i.val/2,h⟩=decide (i.val%2=0) then 2 else 1
  else if i.val=2*v+p.val then 2 else 1

def grid (s : Spec) (x : Bits v) (p : Fin 3) : Panel v :=
  fun i => weight x p i * s.L

theorem weight_side (x : Bits v) (p : Fin 3) (i : Fin v) (σ) :
    weight x p (side i σ)=if x i=σ then 1 else 2 := by
  have e : (side i σ).val / 2 = i.val := by
    simp only [side]
    split <;> omega
  have r : (side i σ).val / 2 < v := e.trans_lt i.isLt
  rw [weight,dif_pos r,show (⟨_,r⟩ : Fin v) = i from Fin.ext e]
  have g : decide ((side i σ).val%2=0)=(!σ) := by
    cases σ <;> simp [side]
  rw [g]
  cases σ <;> cases x i <;> rfl

theorem weight_tag (x : Bits v) (p j : Fin 3) :
    weight x p (tag v j)=if j=p then 2 else 1 := by
  rw [weight,dif_neg (show ¬(tag v j).val / 2 < v by simp only [tag];omega)]
  simp [tag,Fin.ext_iff]

def first (v : ℕ) := weight (v:=v) (fun _ => true) 0
def final (v : ℕ) := weight (v:=v) (fun _ => false) 2
def start (s : Spec) (v : ℕ) := grid (v:=v) s (fun _ => true) 0
def stop (s : Spec) (v : ℕ) := grid (v:=v) s (fun _ => false) 2

end Twin.Capsule
