import Twin.PolyMachineSound

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace TM

def dataAt (c : Config) (b d j : ℕ) :=
  if j=0 then c.state else if j=1 then c.head else if j=2 then c.memory c.head
  else if j=3 then b else if j=4 then d else c.memory (j-5)

def panel (h : ℕ → Config) (b d : ℕ → ℕ) (T N k : ℕ) :=
  let t := k/(N+5)
  if t≤T then dataAt (h t) (b t) (d t) (k%(N+5)) else 0

variable {M : Machine} {x : Data} {T N : ℕ} {h : ℕ → Config} {b d : ℕ → ℕ}

theorem panel_bound (p : M.run x T h) (v : ∀ t, b t≤M.limit ∧ d t≤M.limit)
    (N k : ℕ) : panel h b d T N k≤M.limit+T := by
  unfold panel
  simp only
  split
  · next a =>
      obtain ⟨g,s,r⟩ := bounded p _ a
      have u := v (k/(N+5))
      unfold dataAt
      split_ifs
      · omega
      · omega
      · exact (r _).trans (Nat.le_add_right _ _)
      · omega
      · omega
      exact (r _).trans (Nat.le_add_right _ _)
  exact Nat.zero_le _

theorem panel_eq {t i : ℕ} (g : t≤T) (a : i<N+5) :
    panel h b d T N (cellAddr N t i)=dataAt (h t) (b t) (d t) i := by
  have v : 0<N+5 := by omega
  simp only [panel,cellAddr,Nat.add_mul_div_left _ _ v,Nat.div_eq_of_lt a,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,g,↓reduceIte]

theorem recover {t : ℕ} (g : t≤T) :
    let w := panel h b d T N
    state w N t=(h t).state ∧ head w N t=(h t).head ∧
    seen w N t=(h t).memory (h t).head ∧ write w N t=b t ∧ dir w N t=d t ∧
    ∀ i, i<N → symbol w N t i=(h t).memory i := by
  simp only [state,head,seen,write,dir,symbol]
  refine ⟨panel_eq g (by omega),panel_eq g (by omega),panel_eq g (by omega),
    panel_eq g (by omega),panel_eq g (by omega),?_⟩
  intro i a
  rw [panel_eq g (by omega)]
  have e : i+5≠0 ∧ i+5≠1 ∧ i+5≠2 ∧ i+5≠3 ∧ i+5≠4 := by omega
  simp only [dataAt,e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2,↓reduceIte,Nat.add_sub_cancel]

end TM

end
end Twin.Poly

