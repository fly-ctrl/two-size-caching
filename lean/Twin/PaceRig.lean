import Twin.PacePlace

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace Desk

/-- An input word, number of blocks, bits per block, allowed steps.
The work head is still a physical bit address. -/
structure Seed where
  data : Data
  K : ℕ
  h : ℕ
  T : ℕ
  many : 0<K
  wide : 0<h
  long : 0<T

structure Rule where
  old : ℕ
  input : ℕ
  bit : Bool
  new : ℕ
  write : Bool
  scan : ℕ
  walk : ℕ
  deriving DecidableEq

structure Machine where
  start : ℕ
  rules : List Rule
  accept : List ℕ

abbrev Tape := ℕ → Bool
def mark (w : Tape) (p : ℕ) (b : Bool) : Tape :=
  fun i => if i=p then b else w i

structure Config where
  state : ℕ
  ip : ℕ
  work : ℕ
  mem : Tape

def Seed.symbol (x : Seed) (i : ℕ) := TM.initial x.data i
def Seed.cap (x : Seed) := 2^x.h
def Seed.room (x : Seed) (c : Config) := c.ip≤x.data.length ∧ c.work<x.K*x.h
def Config.perform (c : Config) (r : Rule) : Config :=
  ⟨r.new,TM.move c.ip r.scan,TM.move c.work r.walk,mark c.mem c.work r.write⟩

namespace Machine
variable (M : Machine) (x : Seed)
def first : Config := ⟨M.start,0,0,fun _ => false⟩

def step (c d : Config) :=
  ∃ r ∈ M.rules, c.state=r.old ∧ x.symbol c.ip=r.input ∧ c.mem c.work=r.bit ∧
    d=c.perform r ∧ x.room d

def run (n : ℕ) (e : ℕ → Config) :=
  e 0=M.first ∧ ∀ i, i<n → M.step x (e i) (e (i+1))

def success := ∃ n, n≤x.T ∧ ∃ e, M.run x n e ∧ (e n).state∈M.accept

def parked (e : ℕ → Config) :=
  e 0=M.first ∧ (∀ i, i<x.T → e (i+1)=e i ∨ M.step x (e i) (e (i+1))) ∧
    (e x.T).state∈M.accept

theorem wait (a : M.success x) : ∃ e, M.parked x e := by
  obtain ⟨n,h,e,⟨b,g⟩,u⟩ := a
  refine ⟨fun i => e (min i n),?_,?_,?_⟩
  · simpa
  · intro i _
    by_cases l : i<n
    · simp only [min_eq_left l.le,min_eq_left (show i+1≤n from l)]
      exact Or.inr (g _ l)
    exact Or.inl (congrArg e (by omega))
  simpa only [min_eq_right h] using u

theorem append {n : ℕ} {e : ℕ → Config} {d : Config} (a : M.run x n e)
    (v : M.step x (e n) d) : ∃ y, M.run x (n+1) y ∧ y (n+1)=d := by
  refine ⟨fun i => if i=n+1 then d else e i,⟨by simp [a.1],?_⟩,if_pos rfl⟩
  intro i b
  dsimp only
  rw [if_neg (by omega)]
  by_cases w : i=n
  · subst i
    simpa only [↓reduceIte] using v
  rw [if_neg (by omega)]
  exact a.2 _ (by omega)

theorem erase_idle {e : ℕ → Config} (a : M.parked x e) : M.success x := by
  have b (i : ℕ) (h : i≤x.T) :
      ∃ n, n≤i ∧ ∃ y, M.run x n y ∧ y n=e i := by
    induction i with
    | zero => exact ⟨0,le_rfl,e,⟨a.1,by simp⟩,rfl⟩
    | succ i ih =>
      obtain ⟨n,v,y,g,c⟩ := ih (by omega)
      rcases a.2.1 i h with u|u
      · exact ⟨n,by omega,y,g,c.trans u.symm⟩
      rw [←c] at u
      obtain ⟨f,z,l⟩ := M.append x g u
      exact ⟨n+1,by omega,f,z,l⟩
  obtain ⟨n,v,y,h,g⟩ := b _ le_rfl
  exact ⟨n,v,y,h,g.symm ▸ a.2.2⟩

end Machine

end Desk

end
end Twin.Pace
