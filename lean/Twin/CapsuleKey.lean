import Twin.CapsuleSigned

namespace Twin.Capsule
open Finset Row

namespace CNF
variable {v : ℕ} (G : Source v)

abbrev mass := v+1+G.length

def old (i : Fin v) : Fin (mass G) := ⟨i.val,by unfold mass;omega⟩
def flag : Fin (mass G) := ⟨v,by unfold mass;omega⟩
def extra (i : Fin G.length) : Fin (mass G) := ⟨v+1+i.val,by unfold mass;omega⟩

def row {n} (a b c : Lit n) : Row3 n :=
  fun i => if i=0 then a else if i=1 then b else c

def shift (l : Lit v) : Lit (mass G) := (old G l.1,l.2)
def lock : Row3 (mass G) := fun _ => (flag G,false)
def fst (i : Fin G.length) :=
  row (shift G (G.get i 0)) (shift G (G.get i 1)) (extra G i,true)
def snd (i : Fin G.length) :=
  row (extra G i,false) (shift G (G.get i 2)) (flag G,true)
def rest : Source (mass G) :=
  (List.finRange G.length).flatMap (fun i => [fst G i,snd G i])
def key : Source (mass G) := lock G :: rest G

theorem row_iff {n} (x : Bits n) (a b c : Lit n) :
    check x (row a b c) ↔ holds x a ∨ holds x b ∨ holds x c := by
  constructor
  · rintro ⟨j,h⟩
    have : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases this with rfl|rfl|rfl
    · exact .inl h
    · exact .inr (.inl h)
    exact .inr (.inr h)
  rintro (h|h|h)
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  exact ⟨2,h⟩

theorem test3 (x : Bits v) (c : Row3 v) :
    check x c ↔ holds x (c 0) ∨ holds x (c 1) ∨ holds x (c 2) := by
  have e : c = row (c 0) (c 1) (c 2) := by
    funext j
    have : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases this with rfl|rfl|rfl <;> rfl
  exact (congrArg (check x) e).to_iff.trans (row_iff x _ _ _)

theorem rest_iff (y : Bits (mass G)) : sat (rest G) y ↔
    ∀ i,check y (fst G i) ∧ check y (snd G i) := by
  unfold sat rest
  simp [List.mem_flatMap]
  constructor
  · exact fun h i => ⟨h _ i (.inl rfl),h _ i (.inr rfl)⟩
  rintro h _ i (rfl|rfl)
  · exact (h i).1
  exact (h i).2

theorem key_iff (y : Bits (mass G)) : sat (key G) y ↔
    y (flag G)=false ∧ ∀ i,check y (fst G i) ∧ check y (snd G i) := by
  rw [← rest_iff]
  have r : check y (lock G) ↔ y (flag G)=false :=
    ⟨fun ⟨_,h⟩ => h,fun h => ⟨0,h⟩⟩
  simp [sat,key,r]
end CNF

end Twin.Capsule
