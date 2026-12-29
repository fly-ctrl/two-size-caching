import Twin.PolyCClip

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

abbrev Queue := List Cmd

structure Inst (Q : Type) where
  op : Act
  jump : Option Test
  yes : Q
  no : Q

def go {Q : Type} (q : Q) (a : Act := .skip) : Inst Q := ⟨a,none,q,q⟩

def unfoldOne : Queue → Inst Queue
  | [] => go []
  | .act a :: l => go l a
  | .seq a b :: l => go (a::b::l)
  | .branch t a b :: l => ⟨.skip,some t,a::l,b::l⟩
  | .repeat t f a :: l =>
    let p := a :: .repeat t f a :: l
    if f then ⟨.skip,some t,p,l⟩ else ⟨.skip,some t,l,p⟩

def Inst.passed {Q : Type} (a : Inst Q) (x : Input) (s : Store) :=
  match a.jump with
  | none => true
  | some t => t.eval x s
def Inst.dest {Q : Type} (a : Inst Q) (x : Input) (s : Store) :=
  if a.passed x s then a.yes else a.no
def next (x : Input) (p : Queue × Store) : Queue × Store :=
  ((unfoldOne p.1).dest x p.2, (unfoldOne p.1).op.tick p.2)

def Gets (x : Input) (s u : Store) (q r : Queue) (n : ℕ) :=
  ∃ m, m≤n ∧ (next x)^[m] (q,s)=(r,u)

variable {x : Input} {s u t : Store} {a b : Cmd} {q r l : Queue} {n m : ℕ}

theorem once (g : next x (q,s)=(r,t)) : Gets x s t q r 1 := ⟨1,le_rfl,g⟩

theorem Gets.seq (a : Gets x s u q r n) (b : Gets x u t r l m) :
    Gets x s t q l (n+m) := by
  obtain ⟨k,p,u⟩ := a
  obtain ⟨j,h,v⟩ := b
  refine ⟨k+j,by omega,?_⟩
  rw [Nat.add_comm,Function.iterate_add_apply,u,v]

theorem Gets.mono (a : Gets x s u q r n) (b : n≤m) : Gets x s u q r m :=
  let ⟨k,p,c⟩ := a
  ⟨k,p.trans b,c⟩

theorem loop (z : Test) (b : Bool) :
    next x (.repeat z b a::l,s)=
      (if z.eval x s=b then a::.repeat z b a::l else l,s) := by
  cases b <;> cases h : z.eval x s <;> simp [next,unfoldOne,Inst.dest,Inst.passed,h,Act.tick]

theorem execute (g : Exec x a s t n) (l : Queue) : Gets x s t (a::l) l n := by
  induction g generalizing l with
  | act a s => exact once rfl
  | @seq a b s t v i j _ _ h e =>
    have c : Gets x s s (.seq a b::l) (a::b::l) 1 := once rfl
    exact (c.seq ((h (b::l)).seq (e l))).mono (by omega)
  | @yes z a b s v i p _ h =>
    have c : Gets x s s (.branch z a b::l) (a::l) 1 := by
      apply once
      simp [next,unfoldOne,Inst.dest,Inst.passed,p,Act.tick]
    exact (c.seq (h l)).mono (by omega)
  | @no z a b s v i p _ h =>
    have c : Gets x s s (.branch z a b::l) (b::l) 1 := by
      apply once
      simp [next,unfoldOne,Inst.dest,Inst.passed,p,Act.tick]
    exact (c.seq (h l)).mono (by omega)
  | done p => exact once (by rw [loop,if_neg p])
  | @more z a b s u v i j p _ _ h e =>
    let w := Cmd.repeat z b a::l
    have c : Gets x s s w (a::w) 1 := once (by unfold w; rw [loop,if_pos p])
    exact (c.seq ((h w).seq (e l))).mono (by omega)
  | mono _ e h => exact (h l).mono e

end Counter

end
end Twin.Poly

