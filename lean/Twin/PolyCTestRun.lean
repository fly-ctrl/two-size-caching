import Twin.PolyCInterpreter

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

def empty : Layout := fun _ => none
theorem emptyRoom (k : ℕ) : room empty k := by simp [room,empty]
theorem emptyFetch (s : Store) : fetch empty s=fun _ => 0 := rfl

theorem decideRun (t : Term) : ∃ (c : Cmd) (p : Bound), ∀ x : Input,
    Exec x c init (init.set 0 (t.val (oracle x))) (p.eval x.data.length) := by
  obtain ⟨c,p,g⟩ := interpret access_oracle t 0 empty (emptyRoom 0)
  exact ⟨c,p,fun x => (g x init _ initial_empty ⟨le_rfl,fun _ => Nat.zero_le _⟩).2⟩

theorem printLen (t : Term) : ∃ (c : Cmd) (p : Bound), ∀ x : Input,
    t.val (plain x)≤p.eval x.data.length ∧
    Exec x c init (init.set 0 (t.val (plain x))) (p.eval x.data.length) := by
  obtain ⟨c,p,g⟩ := interpret access_plain t 0 empty (emptyRoom 0)
  exact ⟨c,p,fun x => g x init _ initial_empty ⟨le_rfl,fun _ => Nat.zero_le _⟩⟩

theorem printDigit (t : Term) : ∃ (c : Cmd) (p : Bound),
    ∀ (x : Input) (s : Store) (m : ℕ), s.clear 1 → x.data.length≤m → s.reg 0≤m →
    t.val ((plain x).push (s.reg 0)) ≤ p.eval m ∧
    Exec x c s (s.set 1 (t.val ((plain x).push (s.reg 0)))) (p.eval m) := by
  obtain ⟨c,p,g⟩ := interpret access_plain t 1 (place empty 0) ((emptyRoom 0).push le_rfl)
  refine ⟨c,p,fun x s m a b h => ?_⟩
  have f : scale x (fetch (place empty 0) s) m := by
    rw [fetch_place]
    exact ⟨b,fun j => by cases j; exact h; exact Nat.zero_le _⟩
  have u := g x s m a f
  rw [fetch_place] at u
  exact u

def ink (b : ℕ → Bool) (n i : ℕ) : Option Bool := if i<n then some (b i) else none
def phase (b : ℕ → Bool) (n l : ℕ) :=
  (Store.mk (fun _ => 0) (fun i => if l≤i then ink b n i else none)).set 0 l

theorem phase_start (b : ℕ → Bool) (n : ℕ) : phase b n n=init.set 0 n := by
  have h : (fun i => if n≤i then ink b n i else none)=(fun _ => none) := by
    funext i
    unfold ink
    split_ifs <;> first | rfl | omega
  simp only [phase,h,init]

theorem phase_end (b : ℕ → Bool) (n : ℕ) :
    phase b n 0=⟨fun _ => 0,ink b n⟩ := by
  simp [phase,Store.set,Function.update_eq_self]

end Counter

end
end Twin.Poly
