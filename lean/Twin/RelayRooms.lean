import Twin.RelayTriple

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {r n v : ℕ} {color : Fin n → Fin r} {rel : Fin n → Fin n → Prop}
    {x : Capsule.Bits (slots r n)} {f : Fin r → Fin n}


def rectangle (c : Fin r → Fin n → Row3 v) : Source v :=
  List.ofFn fun j : Fin (r*n) => c j.divNat j.modNat

theorem grid {y : Capsule.Bits v} {c : Fin r → Fin n → Row3 v} :
    CNF.sat (rectangle c) y ↔ ∀ i j,CNF.check y (c i j) := by
  constructor
  · intro h i j
    let k := finProdFinEquiv (i,j)
    have a : k.divNat=i ∧ k.modNat=j := Prod.mk.inj (finProdFinEquiv.symm_apply_apply (i,j))
    have g := h _ (List.mem_ofFn.mpr ⟨k,rfl⟩)
    exact a.1 ▸ a.2 ▸ g
  intro h t e
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp e
  exact h _ _

theorem app {a b : Source v} {y : Capsule.Bits v} :
    CNF.sat (a++b) y ↔ CNF.sat a y ∧ CNF.sat b y := by
  simp [CNF.sat,or_imp,forall_and]

theorem tab {g : Fin n → Row3 v} {y : Capsule.Bits v} :
    CNF.sat (List.ofFn g) y ↔ ∀ i,CNF.check y (g i) := by
  constructor
  · exact fun h i => h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  intro h t e
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp e
  exact h _

noncomputable def clauses (color : Fin n → Fin r) (rel : Fin n → Fin n → Prop) :
    Source (slots r n) :=
  List.ofFn (enter (r:=r) n) ++ List.ofFn (leave (r:=r) n) ++
    rectangle (relay color) ++ rectangle (compare rel r)

structure Valid (color : Fin n → Fin r) (rel : Fin n → Fin n → Prop)
    (x : Capsule.Bits (slots r n)) : Prop where
  openAt : ∀ i,x (flagAt i (0 : Fin (n+1)))=true
  done : ∀ i,x (flagAt i (Fin.last n))=false
  step : ∀ i (j : Fin n),x (flagAt i j.castSucc)=true →
    x (flagAt i j.succ)=true ∨ color j=i ∧ x (node r j)=true
  free : ∀ i j,x (node r i)=true → x (node r j)=true → i≠j → rel i j

theorem valid_iff : CNF.sat (clauses color rel) x ↔ Valid color rel x := by
  rw [clauses,app,app,app,tab,tab,grid,grid]
  simp only [enter,leave,pin_iff,relay_iff,compare_iff]
  constructor
  · exact fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨a,b,c,d⟩
  exact fun v => ⟨⟨⟨v.openAt,v.done⟩,v.step⟩,v.free⟩

theorem Valid.somewhere (a : Valid color rel x) (i : Fin r) :
    ∃ j,color j=i ∧ x (node r j)=true := by
  by_contra b
  have d (j : Fin (n+1)) : x (flagAt i j)=true := by
    induction j using Fin.induction with
    | zero => exact a.openAt i
    | succ j ih => exact (a.step i j ih).resolve_right fun h => b ⟨j,h⟩
  exact Bool.false_ne_true ((a.done i).symm.trans (d _))

def Chosen (color : Fin n → Fin r) (rel : Fin n → Fin n → Prop) (f : Fin r → Fin n) :=
  (∀ i,color (f i)=i) ∧ ∀ i j,i≠j → rel (f i) (f j)

theorem Valid.read (a : Valid color rel x) : ∃ f,Chosen color rel f := by
  choose f e g using a.somewhere
  exact ⟨f,e,fun i j h => a.free _ _ (g i) (g j) (fun b =>
    h ((e i).symm.trans ((congrArg _ b).trans (e j))))⟩

end
end Twin.Relay
