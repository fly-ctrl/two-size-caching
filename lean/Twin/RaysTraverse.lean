import Twin.RaysDescent

namespace Twin.Rays
open Finset Capsule Row
open Seam
noncomputable section

namespace Border
variable {s : Spec} {n C e f D d k a b : ℕ}

variable {v : ℕ} {V W U : Panel v} {σ : Bool} {p : Triple v} {A : Block s (Cols v)}

theorem three (ne : s.x≠s.y) (a : Filled s V)
    (u : Walk (clause s σ p) (capacity s v) V U 0 f D)
    (b : Safe s D (charge s v)) :
    f=0 ∧ Filled s U ∧ Floors s V U ∧ (base s≤D ∨ tested s σ p V U) := by
  have init := u
  obtain ⟨M,g,i,q,k,l,r,h,w⟩ := cut (testedRec ne σ true p 0)
    (Records.seq (testedRec ne σ false p 1) (testedRec ne σ false p 2)) u b
  obtain ⟨x,rfl,t,y⟩ := one ne a l h
  obtain ⟨N,j,z,u',t',l',r',g',n'⟩ := cut (testedRec ne σ false p 1)
    (testedRec ne σ false p 2) r w
  obtain ⟨x',rfl,h',y'⟩ := one ne t l' g'
  obtain ⟨x'',o,h'',y''⟩ := one ne h' r' n'
  refine ⟨o,h'',y.trans (y'.trans y''),?_⟩
  by_cases c : base s≤D
  · exact .inl c
  have : D=0 := by omega
  rw [this] at init
  exact .inr (read_clause a init.packed.1)

theorem many (ne : s.x≠s.y) (a : Filled s V) {n b : ℕ}
    (j : Records A (capacity s v) b)
    (u : Walk (line s σ (List.replicate n p) A) (capacity s v) V U 0 f D)
    (h : Safe s D (n*charge s v+b)) :
    ∃ W d k,d+k=D ∧ Filled s W ∧ Floors s V W ∧
      (n*base s≤d ∨ Found s σ p V W) ∧ Walk A (capacity s v) W U 0 f k ∧ Safe s k b := by
  induction n generalizing V D with
  | zero =>
    rw [zero_mul,zero_add] at h
    exact ⟨V,0,D,zero_add _,a,.refl _ _,.inl (by simp),u,h⟩
  | succ n ih =>
    rw [List.replicate_succ,line] at u
    rw [Nat.succ_mul,add_comm (n*_ ),add_assoc,← List.length_replicate (a:=p) (n:=n)] at h
    obtain ⟨X,g,i,q,m,l,r,z,b'⟩ := cut (clauseRec ne σ p)
      (lineRec ne j σ (List.replicate n p)) u h
    rw [List.length_replicate] at b'
    obtain ⟨rfl,k,t,y⟩ := three ne a l z
    obtain ⟨W,d,o,w,k',t',y',o',v'⟩ := ih k r b'
    refine ⟨W,i+d,o,by omega,k',t.trans t',?_,o',v'⟩
    rcases y with c|c
    · rcases y' with z|⟨Y,I,x,g,i⟩
      · exact .inl (by rw [Nat.succ_mul];omega)
      exact .inr ⟨Y,I,t.trans x,g,i⟩
    exact .inr ⟨V,X,.refl _ _,c,t'⟩

end Border

end

end Twin.Rays
