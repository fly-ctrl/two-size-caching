import Twin.PolyCGuess

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

theorem local_form {A : Language} (a : LocalNP A) :
    ∃ t : Term, ∀ x, A x ↔ ∃ b, t.val (oracle ⟨x,b⟩)=0 := by
  obtain ⟨r,L,u,h⟩ := a
  obtain ⟨t,g⟩ := checked u
  refine ⟨t,fun x => ?_⟩
  rw [h]
  constructor
  · rintro ⟨w,f,z⟩
    obtain ⟨b,d⟩ := gather f
    refine ⟨b,(g ⟨x,b⟩).mpr ?_⟩
    change ∀ i : Fin (L.rows x), L.ok x i.val
      (fun j => blockAt (L.bound x) b (L.addr x i.val j))
    rw [d]
    exact z
  rintro ⟨b,f⟩
  exact ⟨guesses L ⟨x,b⟩,blockAt_le _ _,(g _).mp f⟩

theorem window (t : Term) {a b : Env} {k : ℕ} (e : a.arg=b.arg)
    (h : ∀ i, i≤k → a.input i=b.input i) (c : t.cost a≤k) :
    t.val a=t.val b := by
  induction t generalizing a b with
  | lit _ => rfl
  | var i => exact congrFun e i
  | read t g =>
    rw [Term.cost] at c
    have y : t.cost a≤k := by omega
    simp only [Term.val,← g e h y,h _ ((t.le_cost _).trans y)]
  | bin o t u y v =>
    rw [Term.cost] at c
    simp only [Term.val,y e h (by omega),v e h (by omega)]
  | cond p t u g y v =>
    rw [Term.cost] at c
    simp only [Term.val,g e h (by omega),y e h (by omega),v e h (by omega)]
  | loop n u y v =>
    rw [Term.cost] at c
    have d := y e h (by omega)
    simp only [Term.val]
    generalize n.val b=m at *
    subst m
    apply sum_congr rfl
    intro i _
    have p := single_le_sum (f:=fun j : Fin (n.val a) => u.cost (a.push j.val))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    refine v (a:=a.push i.val) (b:=b.push i.val) ?_ h (by omega)
    exact congrArg (fun f => push f i.val) e

end Counter

end
end Twin.Poly
