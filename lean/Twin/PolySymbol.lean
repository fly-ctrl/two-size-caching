import Twin.PolyMachine

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace TM

def Rule.size (r : Rule) := r.source+r.read+r.target+r.write+r.direction
def Machine.limit (M : Machine) := 2+M.start+∑ r ∈ M.table, r.size

def Safe (M : Machine) (c : Config) (t : ℕ) :=
  c.state≤M.limit ∧ c.head≤t ∧ ∀ i, c.memory i≤M.limit

variable {M : Machine} {x : Data} {T : ℕ} {h : ℕ → Config}

theorem rule_limit {q a u b d : ℕ} (c : M.permit q a u b d)
    (s : q≤M.limit) (m : a≤M.limit) : u≤M.limit ∧ b≤M.limit ∧ d≤M.limit := by
  rcases c with ⟨rfl,rfl,rfl⟩ | y
  · exact ⟨s,m,Nat.zero_le _⟩
  have f := single_le_sum (f:=Rule.size) (fun _ _ => Nat.zero_le _) y
  change q+a+u+b+d≤∑ r ∈ M.table, r.size at f
  unfold Machine.limit
  omega

theorem bounded (p : M.run x T h) (i : ℕ) (a : i≤T) : Safe M (h i) i := by
  induction i with
  | zero =>
    rw [p.1]
    have c : 2+M.start≤M.limit := Nat.le_add_right _ _
    refine ⟨le_trans (Nat.le_add_left _ _) c,le_rfl,?_⟩
    intro i
    change initial x i≤M.limit
    unfold initial
    split_ifs <;> omega
  | succ i ih =>
    obtain ⟨q,f,g⟩ := ih (Nat.le_of_lt a)
    obtain ⟨b,d,l,u,v⟩ := p.2.1 i a
    have z := rule_limit l q (g _)
    refine ⟨z.1,u.trans_le ((move_le _ _).trans (Nat.succ_le_succ f)),?_⟩
    intro j
    rw [v]
    split
    · exact z.2.1
    exact g _

theorem moves (p : M.run x T h) : ∃ b d : ℕ → ℕ, ∀ t,
    b t≤M.limit ∧ d t≤M.limit ∧ (t<T →
    M.permit (h t).state ((h t).memory (h t).head) (h (t+1)).state (b t) (d t) ∧
    (h (t+1)).head=move (h t).head (d t) ∧
    ∀ i, (h (t+1)).memory i=if i=(h t).head then b t else (h t).memory i) := by
  have f (t : ℕ) : ∃ b d, b≤M.limit ∧ d≤M.limit ∧ (t<T →
      M.permit (h t).state ((h t).memory (h t).head) (h (t+1)).state b d ∧
      (h (t+1)).head=move (h t).head d ∧
      ∀ i, (h (t+1)).memory i=if i=(h t).head then b else (h t).memory i) := by
    by_cases y : t<T
    · obtain ⟨b,d,l,u,v⟩ := p.2.1 t y
      have z := bounded p t y.le
      have c := rule_limit l z.1 (z.2.2 _)
      exact ⟨b,d,c.2.1,c.2.2,fun _ => ⟨l,u,v⟩⟩
    exact ⟨0,0,Nat.zero_le _,Nat.zero_le _,fun h => (y h).elim⟩
  choose b d k using f
  exact ⟨b,d,k⟩

end TM

end
end Twin.Poly
