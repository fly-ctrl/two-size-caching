import Twin.PolyMeter

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Term

def keep (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f n+1

def rename (f : ℕ → ℕ) : Term → Term
  | .lit n => .lit n
  | .var i => .var (f i)
  | .read a => .read (a.rename f)
  | .bin p a b => .bin p (a.rename f) (b.rename f)
  | .cond c a b => .cond (c.rename f) (a.rename f) (b.rename f)
  | .loop n b => .loop (n.rename f) (b.rename (keep f))

theorem rename_val (t : Term) (e e' : Env) (f : ℕ→ℕ) (q : e'.input=e.input)
    (a : ∀ i, e'.arg (f i)=e.arg i) : (t.rename f).val e'=t.val e := by
  induction t generalizing e e' f with
  | lit _ => rfl
  | var i => exact a i
  | read t h => simp only [rename,val,h _ _ f q a,q]
  | bin p b c h g => simp only [rename,val,h _ _ f q a,g _ _ f q a]
  | cond u b c h g s => simp only [rename,val,h _ _ f q a,g _ _ f q a,s _ _ f q a]
  | loop n b h g =>
    simp only [rename,val]
    have he := h _ _ f q a
    generalize (rename f n).val e' = m at *
    subst m
    apply sum_congr rfl
    intro i _
    apply g (e.push _) (e'.push _) _ q
    intro j
    cases j with
    | zero => rfl
    | succ j => exact a j

end Term

def Easy (R : D → Env) (f : D → ℕ) := ∃ t : Term, ∀ x, t.val (R x) = f x

theorem Easy.power {f : D → ℕ} (h : Easy R f) :
    ∃ t : Term, ∃ d : ℕ, ∀ x n, (R x).small n →
       t.val (R x)=f x ∧ f x≤t.cost (R x) ∧ t.cost (R x)≤(n+2)^d := by
  obtain ⟨t,u⟩ := h
  obtain ⟨d,g⟩ := t.polynomial
  exact ⟨t,d,fun x n a => ⟨u x,(u x) ▸ (g _ _ a).1,(g _ _ a).2⟩⟩

structure View (R : D → Env) (S : D' → Env) (p : D' → D) : Prop where
  input : ∀ i, (S i).input=(R (p i)).input
  act : ∀ ⦃f⦄, Easy R f → Easy S (fun i => f (p i))

instance {p : D' → D} : CoeFun (View R S p)
    (fun _ => ∀ ⦃f⦄, Easy R f → Easy S (fun i => f (p i))) := ⟨View.act⟩

theorem View.id (R : D → Env) : View R R id := ⟨fun _ => rfl,fun _ a => a⟩

theorem View.thenView {p : D' → D} {q : D'' → D'} (a : View R S p) (b : View S U q) :
    View R U (fun i => p (q i)) :=
  ⟨fun i => (b.input i).trans (a.input _),fun _ h => b (a h)⟩

theorem View.push {p : D' → D} {g : D' → ℕ}
    (h : ∀ i, S i=(R (p i)).push (g i)) : View R S p := by
  refine ⟨fun i => ?_,?_⟩
  · rw [h]
    rfl
  rintro t ⟨b,u⟩
  refine ⟨b.rename Nat.succ,fun i => ?_⟩
  dsimp only
  rw [h,← u]
  exact Term.rename_val _ _ _ _ rfl (fun _ => rfl)

abbrev Span (n : D → ℕ) := (i : D) × Fin (n i)
def next (R : D → Env) (n : D → ℕ) (x : Span n) := (R x.1).push x.2.val
theorem down (R : D → Env) (n : D → ℕ) : View R (next R n) Sigma.fst :=
  View.push (g:=fun x => x.2.val) (fun _ => rfl)

theorem index (R : D → Env) (n : D → ℕ) : Easy (next R n) (fun i => i.2.val) :=
  ⟨.var 0, fun _ => rfl⟩

end
end Twin.Poly
