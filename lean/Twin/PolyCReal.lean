import Twin.PolyCTransfer

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

abbrev Args := ℕ → ℕ
abbrev Fun := Input → Args → ℕ
abbrev Layout := ℕ → Option ℕ
def push (y : Args) (k : ℕ) : Args := fun i => Nat.casesOn i k y
def room (r : Layout) (k : ℕ) := ∀ i j, r i=some j → j<k
def fetch (r : Layout) (s : Store) : Args := fun i =>
  match r i with
  | none => 0
  | some j => s.reg j
def place (r : Layout) (j : ℕ) : Layout := fun i => Nat.casesOn i (some j) r
def scale (x : Input) (y : Args) (m : ℕ) := x.data.length≤m ∧ ∀ i, y i ≤ m

theorem room.mono {r : Layout} {k j : ℕ} (h : room r k) (e : k≤j) :
    room r j := fun i u p => (h i u p).trans_le e

theorem room.push {r : Layout} {k j : ℕ} (h : room r k) (e : k≤j) :
    room (place r j) (j+1) := by
  intro i a b
  cases i with
  | zero =>
    have y : some j=some a := b
    rw [← Option.some.inj y]; exact Nat.lt_succ_self _
  | succ i => exact ((h i a b).trans_le e).trans (Nat.lt_succ_self _)

theorem room.fetch {r : Layout} {k j : ℕ} (h : room r k)
    (s : Store) (n : ℕ) (e : k≤j) : Counter.fetch r (s.set j n)=Counter.fetch r s := by
  funext i
  unfold Counter.fetch
  cases f : r i with
  | none => rfl
  | some u => exact s.other _ ((h _ _ f).trans_le e).ne

theorem fetch_place (r : Layout) (s : Store) (j : ℕ) :
    fetch (place r j) s=push (fetch r s) (s.reg j) := by
  funext i
  cases i <;> rfl

def Impl (f : Fun) := ∀ k r, room r k → ∃ (c : Cmd) (p : Bound),
    ∀ (x : Input) (s : Store) (m : ℕ), s.clear k → scale x (fetch r s) m →
      f x (fetch r s)≤p.eval m ∧ Exec x c s (s.set k (f x (fetch r s))) (p.eval m)

theorem Impl.congr {f g : Fun} (a : Impl f) (h : ∀ x y, f x y=g x y) : Impl g :=
  (funext (fun x => funext (h x)) : f=g) ▸ a

theorem Impl.lift {f : Fun} (a : Impl f) : Impl (fun x y => f x (fun i => y (i+1))) := by
  intro k r h
  obtain ⟨c,p,b⟩ := a k (fun i => r (i+1)) (fun _ _ e => h _ _ e)
  exact ⟨c,p,fun x s m z d => b x s m z ⟨d.1,fun _ => d.2 _⟩⟩

theorem num (n : ℕ) : Impl (fun _ _ => n) := by
  intro k r h
  refine ⟨fill k n,.fixed (n*2+1),fun x s m a _ => ?_⟩
  exact ⟨show n≤n*2+1 by omega,literal x (a _ le_rfl) n⟩

def twicePlus := Bound.scale * Bound.fixed 2 + Bound.fixed 1
theorem input_len : Impl (fun x _ => x.data.length) := by
  intro k r h
  refine ⟨length k,twicePlus,fun x s m z a => ?_⟩
  have := a.1
  change x.data.length≤m*2+1 ∧ Exec _ _ _ _ (m*2+1)
  exact ⟨by omega,(count x (z _ le_rfl)).mono (by omega)⟩

theorem variable_at (i : ℕ) : Impl (fun _ y => y i) := by
  intro k r h
  cases e : r i with
  | none =>
    refine ⟨.act .skip,.fixed 1,fun x s m z a => ?_⟩
    dsimp only
    have f : fetch r s i=0 := by simp [fetch,e]
    rw [f,Store.same (z k le_rfl)]
    exact ⟨Nat.zero_le _,Exec.act _ _⟩
  | some j =>
    refine ⟨copy j k,twicePlus,fun x s m z a => ?_⟩
    dsimp only
    have f : fetch r s i=s.reg j := by simp [fetch,e]
    have y := a.2 i
    rw [f] at y ⊢
    change s.reg j≤m*2+1 ∧ Exec _ _ _ _ (m*2+1)
    exact ⟨by omega,(clone x (z _ le_rfl) (h i j e).ne').mono (by omega)⟩

end Counter

end
end Twin.Poly
