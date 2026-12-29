import Twin.PolyCRead

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

variable {k : ℕ} {s : Store} {x : Input}

def pair (s : Store) (k a i : ℕ) := (s.set k a).set (k+1) i

theorem pair_clear (e : s.clear k) (a i : ℕ) : (pair s k a i).clear (k+2) :=
  (e.high a).high i

theorem pair_get (s : Store) (k a i : ℕ) : (pair s k a i).reg (k+1)=i := by
  simp only [pair,Store.get]

theorem pair_fetch {r : Layout} (h : room r k) (s : Store) (a i : ℕ) :
    fetch (place r (k+1)) (pair s k a i)=push (fetch r s) i := by
  rw [fetch_place,pair_get]
  unfold pair
  rw [h.fetch _ _ (Nat.le_succ _),h.fetch _ _ le_rfl]

theorem accumulate (x : Input) (e : s.clear k) (a i b : ℕ) :
    Exec x (transfer true k (k+2)) ((pair s k a i).set (k+2) b)
      (pair s k (a+b) i) (b*4+1) := by
  have d : k+1≠k := by omega
  have g := run_transfer (i:=k) (j:=k+2) x true (by omega) (s.set (k+1) i) a b
  rw [Store.swap _ _ _ d,Store.swap _ _ _ d] at g
  have v := pair_clear e (adjust true a b) i (k+2) le_rfl
  unfold pair at v
  rw [Store.same v] at g
  exact g

def sumTo (b : ℕ → ℕ) (n : ℕ) := ∑ i : Fin n,b i.val
theorem sum_zero (b : ℕ → ℕ) : sumTo b 0=0 := by simp [sumTo]
theorem sum_succ (b : ℕ → ℕ) (n : ℕ) : sumTo b (n+1)=sumTo b n+b n := by
  unfold sumTo
  rw [Fin.sum_univ_castSucc]
  rfl

def iteration (k : ℕ) (d : Cmd) :=
  Cmd.repeat (.pos (k+1)) true (.seq (.act (.down (k+1))) (.seq d (transfer true k (k+2))))

theorem accumulate_loop (e : s.clear k) (d : Cmd) (b : ℕ → ℕ) (n m : ℕ)
    (v : ∀ a i, i<n → b i≤m ∧ Exec x d (pair s k a i)
      ((pair s k a i).set (k+2) (b i)) m) (a : ℕ) :
    Exec x (iteration k d) (pair s k a n) (s.set k (a+sumTo b n)) (n*(m*5+5+1)+1) := by
  induction n generalizing a with
  | zero =>
    rw [sum_zero,Nat.add_zero]
    unfold pair
    rw [Store.same ((e.high a) _ le_rfl)]
    rw [Nat.zero_mul,Nat.zero_add]
    apply Exec.done
    simp [Test.eval,(e.high a) _ le_rfl]
  | succ n ih =>
    obtain ⟨y,f⟩ := v a n (Nat.lt_succ_self _)
    have l := f.seq (accumulate x e a n (b n))
    have c := (down x (s.set k a) (k+1) n).seq l
    have g := ih (fun z i h => v z i (Nat.lt_succ_of_lt h)) (a+b n)
    rw [sum_succ,show a+(sumTo b n+b n)=a+b n+sumTo b n by omega,Nat.succ_mul]
    unfold iteration at *
    refine (Exec.more ?_ c g).mono (by omega)
    simp [Test.eval]

end Counter

end
end Twin.Poly
