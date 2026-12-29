import Twin.Repeat

namespace Twin.Calendar
open Net Finset
variable {n : ℕ}

def crates (A : Fin n → Net) : Bundle n :=
  ⟨fun i => (A i).count, fun _ => ⟨0,0,0,0,0⟩⟩

def catalog (A : Fin n → Net) : Number (Σ i, (A i).Id) :=
  let e : (Σ i, (A i).Id) ≃ (crates A).net.Id := Equiv.sigmaCongrRight
    (fun i => (A i).num.bij)
  { code := fun i => (crates A).numbers.code (e i)
    bound := by
      intro i
      rw [Fintype.card_congr e]
      exact (crates A).numbers.bound _
    unique := (crates A).numbers.unique.comp e.injective }

def stack (A : Fin n → Net) : Net where
  Id := Σ i, (A i).Id
  num := catalog A
  job x := (A x.1).job x.2

def onStack {A : Fin n → Net} (p : ∀ i, (A i).Pick) : (stack A).Pick :=
  fun x => p x.1 x.2

theorem stack_eval (A : Fin n → Net) (p : (stack A).Pick) (f : Job → ℕ) :
    (stack A).eval p f = ∑ i, (A i).eval (fun j => p ⟨i,j⟩) f := by
  change (∑ x : Σ i, (A i).Id, if p x then f ((A x.1).job x.2) else 0) = _
  rw [Fintype.sum_sigma]
  rfl

theorem stack_count (A : Fin n → Net) : (stack A).count = ∑ i, (A i).count :=
  Fintype.card_sigma

theorem stack_block {s : Spec} {m u v : ℕ} {A : Fin n → Net}
    (h : u < v) (a : ∀ i, Block s m (A i) u v) : Block s m (stack A) u v :=
  ⟨⟨fun x => (a x.1).good.bounds x.2,fun x => (a x.1).good.cols x.2,
     fun x => (a x.1).good.sizes x.2,fun x => (a x.1).good.span x.2⟩,
     fun x => (a x.1).street x.2,h⟩

theorem stack_route {u v : ℕ} {A : Fin n → Net} {C : Row n} {F G : Fin n → Port}
    (a : ∀ i, Route (A i) (C i) u v (F i) (G i)) :
    Route (stack A) (∑ i, C i) u v (fun r => ∑ i, F i r) (fun r => ∑ i, G i r) := by
  choose p hold l r using a
  refine ⟨onStack p,⟨?_,?_⟩,?_,?_⟩
  · intro t b e
    rw [level,stack_eval]
    exact sum_congr rfl fun i _ => (hold i).full t b e
  · intro t b e w
    rw [starts,stops,stack_eval,stack_eval]
    exact sum_le_sum fun i _ => (hold i).bal t b e w
  · intro w
    rw [starts,stack_eval]
    exact sum_le_sum fun i _ => l i w
  intro w
  rw [stops,stack_eval]
  exact sum_le_sum fun i _ => r i w

theorem route_empty (N : Net) (u v : ℕ) :
    Route N 0 u v (fun _ => 0) (fun _ => 0) := by
  refine ⟨none N,⟨?_,?_⟩,?_,?_⟩
  all_goals intros; simp [level,starts,stops,eval,none]

def bunch (N : Net) (m : ℕ) := stack (fun _ : Fin m => N)

theorem bunch_eval (N : Net) (m : ℕ) (p : (bunch N m).Pick) (f : Job → ℕ) :
    (bunch N m).eval p f = ∑ i : Fin m, N.eval (fun j => p ⟨i,j⟩) f :=
  stack_eval (fun _ : Fin m => N) _ _

theorem bunch_route {N : Net} {m c C u v i j : ℕ} (h : c ≤ m)
    (a : Route N C u v (single i C) (single j C)) :
    Route (bunch N m) (C*c) u v (single i (C*c)) (single j (C*c)) := by
  let P := fun l : Fin m => if l.val < c then C else 0
  have val : ∑ l, P l = C*c := by
    have card : (univ.filter (fun l : Fin m => l.val < c)).card = c := by
      have e : (univ.filter (fun l : Fin m => l.val < c)) =
          (univ : Finset (Fin c)).map (Fin.castLEEmb h) := by
        ext x
        simp only [mem_filter,mem_univ,true_and,mem_map]
        exact ⟨fun z => ⟨⟨x.val,z⟩,rfl⟩,by rintro ⟨y,rfl⟩;exact y.isLt⟩
      simp [e]
    unfold P
    rw [← sum_filter,sum_const,card,smul_eq_mul,mul_comm]
  have b (l : Fin m) : Route N (P l) u v (single i (P l)) (single j (P l)) := by
    unfold P
    split
    · exact a
    have z (i : ℕ) : single i 0 = fun _ => 0 := by funext r; simp [single]
    rw [z,z]; exact route_empty N u v
  have eq (i : ℕ) : (fun r => ∑ l, single i (P l) r) = single i (C*c) := by
    funext r
    by_cases h : i ≤ r <;> simp [single,h,val]
  have all := stack_route (A:=fun _ : Fin m => N) b
  rw [val,eq,eq] at all
  exact all

end Twin.Calendar
