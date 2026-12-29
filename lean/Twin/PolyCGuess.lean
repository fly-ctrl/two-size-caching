import Twin.PolyCOracle

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

def blockAt (k : ℕ) (bits : ℕ → Bool) (a : ℕ) :=
  sumTo (fun i => (bits (i+k*a)).toNat) k

theorem blockAt_le (k : ℕ) (w : ℕ → Bool) (a : ℕ) : blockAt k w a ≤ k := by
  have e := sumTo_le (b:=fun i => (w (i+k*a)).toNat) (n:=k) (m:=1) (fun _ _ => Bool.toNat_le _)
  simpa only [Nat.mul_one,blockAt] using e

theorem gather {k : ℕ} {w : ℕ → ℕ} (b : ∀ i, w i≤k) :
    ∃ g, blockAt k g=w := by
  let g := fun i => decide (i%k+1≤w (i/k))
  refine ⟨g,?_⟩
  funext i
  have h : blockAt k g i=sumTo (fun j => if j+1≤w i then 1 else 0) k := by
    unfold blockAt sumTo
    apply sum_congr rfl
    intro j _
    have e : 0<k := (Nat.zero_le _).trans_lt j.isLt
    simp only [g,Nat.add_mul_div_left _ _ e,Nat.div_eq_of_lt j.isLt,Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
    by_cases a : j.val+1≤w i <;> simp [a]
  rw [h,count_le,min_eq_left (b i)]

variable {r : ℕ} {L : Check Data r} {p : D → Input} {t : D → ℕ}

def guesses (L : Check Data r) (x : Input) := blockAt (L.bound x.data) x.guess

theorem guessEasy (u : Uniform tape L) (h : View oracle R p) {a : D → ℕ} (e : Easy R a) :
    Easy R (fun x => guesses L (p x) (a x)) := by
  have b := (base h).easy u.bound
  unfold guesses blockAt sumTo
  apply b.collect
  intro T V q w i g
  exact guess (h.thenView w) (g.add (w (b.mul e)))

theorem addrEasy (u : Uniform tape L) (h : View oracle R p) (e : Easy R t) (j : Fin r) :
    Easy R (fun x => L.addr (p x).data (t x) j) := by
  let v := fun (_ : D) (_ : Fin 0) => 0
  have a := u.addr (project p t v) (rowEasy p t v) j
  exact (probesModel h e (v:=v) (fun _ => Poly.num _ 0)).easy a

def CheckRow (L : Check Data r) (x : Input) (t : ℕ) :=
  L.ok x.data t (fun j => guesses L x (L.addr x.data t j))

theorem gateFast (u : Uniform tape L) (h : View oracle R p) (e : Easy R t) :
    Fast R (fun x => CheckRow L (p x) (t x)) := by
  let v := fun x j => guesses L (p x) (L.addr (p x).data (t x) j)
  have a := u.ok (project p t v) (rowEasy p t v) (a:=v) (colEasy p t v)
  exact (probesModel h e (v:=v) (fun j => guessEasy u h (addrEasy u h e j))).fast a

theorem checked (u : Uniform tape L) :
    Fast oracle (fun x => ∀ i : Fin (L.rows x.data), CheckRow L x i.val) := by
  apply ((base (View.id oracle)).easy u.rows).all
  intro T V q w i e
  exact gateFast u w e

end Counter

end
end Twin.Poly
