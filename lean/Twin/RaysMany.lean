import Twin.RaysIntact

namespace Twin.Rays
open Finset Capsule Row

variable {s : Spec} {v : ℕ} {V U : Panel v} {σ : Bool} {e : Triple v}
    {f D : ℕ} {B : Block s (Cols v)}

theorem three (co : Nat.Coprime s.a s.b) (a : Filled s V)
    (u : Walk (clause s σ e) (capacity s v) V U 0 f D) (b : D<limit s) :
    f=0 ∧ Filled s U ∧ Floors s V U ∧ (bottom s≤D ∨ tested s σ e V U) := by
  have init := u
  obtain ⟨M,g,p,q,k,l,r⟩ := u.split
  obtain ⟨x,rfl,h,y⟩ := one co a l (by omega)
  obtain ⟨N,j,z,w,t,l',r'⟩ := r.split
  obtain ⟨x',rfl,h',y'⟩ := one co h l' (by omega)
  obtain ⟨x'',o,h'',y''⟩ := one co h' r' (by omega)
  refine ⟨o,h'',y.trans (y'.trans y''),?_⟩
  by_cases c : bottom s≤D
  · exact .inl c
  have : D=0 := by omega
  rw [this] at init
  exact .inr (read_clause a init.packed.1)

def Found (s : Spec) (σ : Bool) (e : Triple v) (V U : Panel v) :=
  ∃ A X,Floors s V A ∧ tested s σ e A X ∧ Floors s X U

theorem many (co : Nat.Coprime s.a s.b) (a : Filled s V) {n : ℕ}
    (u : Walk (line s σ (List.replicate n e) B) (capacity s v) V U 0 f D)
    (b : D<limit s) :
    ∃ W d k, d+k=D ∧ Filled s W ∧ Floors s V W ∧
      (n*bottom s≤d ∨ Found s σ e V W) ∧ Walk B (capacity s v) W U 0 f k := by
  induction n generalizing V D with
  | zero => exact ⟨V,0,D,zero_add _,a,.refl _ _,.inl (by simp),u⟩
  | succ n ih =>
    rw [List.replicate_succ,line] at u
    obtain ⟨X,g,p,q,m,l,r⟩ := u.split
    obtain ⟨rfl,h,t,y⟩ := three co a l (by omega)
    obtain ⟨W,d,k,w,h',t',y',o⟩ := ih h r (by omega)
    refine ⟨W,p+d,k,by omega,h',t.trans t',?_,o⟩
    rcases y with c|c
    · rcases y' with z|⟨A,I,x,j,i⟩
      · exact .inl (by rw [Nat.succ_mul];omega)
      exact .inr ⟨A,I,t.trans x,j,i⟩
    exact .inr ⟨V,X,.refl _ _,c,t'⟩

def copies (s : Spec) (es : List (Triple v)) :=
  es.flatMap fun e => List.replicate s.a e

theorem append (s : Spec) (σ : Bool) (l r : List (Triple v)) (P : Block s (Cols v)) :
    line s σ (l++r) P=line s σ l (line s σ r P) := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [List.cons_append,line,ih]

structure Chain (s : Spec) (σ : Bool) (es : List (Triple v)) (V U : Panel v) : Prop where
  down : Floors s V U
  full : Filled s U
  has : ∀ e∈es,Found s σ e V U

theorem series (co : Nat.Coprime s.a s.b) (a : Filled s V) {es : List (Triple v)}
    (u : Walk (line s σ (copies s es) B) (capacity s v) V U 0 f D) (b : D<limit s) :
    ∃ W k,k≤D ∧ Chain s σ es V W ∧ Walk B (capacity s v) W U 0 f k := by
  induction es generalizing V D with
  | nil => exact ⟨V,D,le_rfl,⟨.refl _ _,a,by simp⟩,u⟩
  | cons e es ih =>
    simp only [copies,List.flatMap_cons,append] at u
    obtain ⟨W,d,k,m,h,t,g,z⟩ := many co a u b
    obtain ⟨X,j,r,q,l⟩ := ih h z (by omega)
    refine ⟨X,j,by omega,⟨t.trans q.down,q.full,?_⟩,l⟩
    intro i a'
    rcases List.mem_cons.mp a' with rfl|c
    · rcases g with g|⟨A,I,x,y,g⟩
      · have := enough s
        omega
      exact ⟨A,I,x,y,g.trans q.down⟩
    obtain ⟨A,I,x,y,o⟩ := q.has i c
    exact ⟨A,I,t.trans x,y,o⟩

end Twin.Rays
