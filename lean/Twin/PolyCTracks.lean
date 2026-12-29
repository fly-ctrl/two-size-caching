import Twin.PolyCLetters

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

variable {K : ℕ}
def cells (K : ℕ) (x : Input) (s : Store) (i : ℕ) : Letter K :=
  ⟨x.data[i]?,s.out i,decide (i=0),x.guess i,fun j => decide (s.reg j.val=i)⟩
def Letter.mark (a : Letter K) (k : ℕ) := if h : k<K then a.marks ⟨k,h⟩ else false
def Letter.alter (a : Letter K) (k : ℕ) (v : Bool) : Letter K :=
  {a with marks := fun j => if j.val=k then v else a.marks j}
def Letter.print (a : Letter K) (v : Bool) := {a with out:=some v}
def Letter.first (a : Letter K) := {a with home:=true,marks:=fun _ : Fin K => true}
def Letter.guess (a : Letter K) (b : Bool) := {a with aux:=b}

theorem mark_at (x : Input) (s : Store) (i : ℕ) {k : ℕ} (g : k<K) :
    (cells K x s i).mark k=decide (s.reg k=i) := by
  rw [Letter.mark,dif_pos g]
  rfl

theorem original (x : Data) (i : ℕ) :
    (stamp K (bare K x[i]?))=TM.initial x i :=
  (stamp_bare _ _).trans (reading x i)

theorem output_cell (x : Input) (s : Store) (i : ℕ) :
    outCode K (stamp K (cells K x s i))=rawCode (s.out i) :=
  decode_output _

theorem no_write (l : ℕ → Letter K) (i : ℕ) :
    Function.update l i (l i)=l := Function.update_eq_self _ _

theorem print_cell (K : ℕ) (x : Input) (s : Store) (k : ℕ) (b : Bool) :
    Function.update (cells K x s) (s.reg k) ((cells K x s (s.reg k)).print b) =
    cells K x (s.put k b) := by
  funext i
  by_cases h : i=s.reg k
  · subst i
    simp only [cells,Function.update_self,Store.put,Letter.print]
    rfl
  simp only [cells,Function.update_of_ne h,Store.put]
  rfl

def missing (K : ℕ) (x : Input) (s : Store) (k : ℕ) (i : ℕ) :=
  (cells K x s i).alter k false

theorem unmark (K : ℕ) (x : Input) (s : Store) (k : ℕ) :
    Function.update (cells K x s) (s.reg k) ((cells K x s (s.reg k)).alter k false) =
    missing K x s k := by
  funext i
  by_cases h : i=s.reg k
  · subst i
    rw [Function.update_self]
    rfl
  rw [Function.update_of_ne h]
  simp only [missing,cells,Letter.alter]
  congr 1
  funext j
  split
  · next e => simp only [e,Ne.symm h,decide_false]
  rfl

theorem mark (K : ℕ) (x : Input) (s : Store) (k i : ℕ) :
    Function.update (missing K x s k) i ((missing K x s k i).alter k true) =
    cells K x (s.set k i) := by
  funext j
  by_cases e : j=i
  · subst j
    simp only [Function.update_self,missing,cells,Letter.alter,Store.set]
    congr 1
    funext u
    by_cases g : u.val=k <;> simp [g]
  rw [Function.update_of_ne e]
  simp only [missing,cells,Letter.alter,Store.set]
  congr 1
  funext u
  by_cases g : u.val=k <;> simp [g,Ne.symm e]

end Counter

end
end Twin.Poly
