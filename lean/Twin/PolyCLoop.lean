import Twin.PolyCAccumulate

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

variable {f g : Fun}

theorem sumTo_le {b : ℕ → ℕ} {n m : ℕ} (v : ∀ i, i<n → b i≤m) :
    sumTo b n≤n*m := by
  refine le_trans (b:=∑ _ : Fin n,m) ?_ ?_
  · exact sum_le_sum fun i _ => v _ i.isLt
  simp

theorem Impl.sum (a : Impl f) (b : Impl g) :
    Impl (fun x y => sumTo (fun i => g x (push y i)) (f x y)) := by
  intro k r h
  obtain ⟨c,p,l⟩ := a (k+1) r (h.mono (Nat.le_succ _))
  obtain ⟨d,q,u⟩ := b (k+2) (place r (k+1)) (h.push (Nat.le_succ _))
  let z := (Bound.scale+p).plug q
  refine ⟨.seq c (iteration k d),p+p*(z* .fixed 5+ .fixed 6)+ .fixed 2,?_⟩
  intro x s m e w
  obtain ⟨β,f'⟩ := l x s m (e.mono (Nat.le_succ _)) w
  let y := fetch r s
  let n := f x y
  let funY := fun i => g x (push y i)
  let Q := q.eval (m+p.eval m)
  have v (a i : ℕ) (j : i<n) : funY i ≤ Q ∧
      Exec x d (pair s k a i) ((pair s k a i).set (k+2) (funY i)) Q := by
    have u' := u x _ (m+p.eval m) (pair_clear e a i)
    rw [pair_fetch h] at u'
    apply u'
    refine ⟨w.1.trans (Nat.le_add_right _ _),?_⟩
    intro t
    cases t with
    | zero => exact j.le.trans (β.trans (Nat.le_add_left _ _))
    | succ t => exact (w.2 _).trans (Nat.le_add_right _ _)
  have run := accumulate_loop e d funY n Q v 0
  rw [show Q*5+5+1=Q*5+6 by omega,pair,Store.same (e _ le_rfl),Nat.zero_add] at run
  have l := sumTo_le (fun i j => (v 0 i j).1)
  dsimp only [z,Bound.add_eq,Bound.mul_eq,Bound.eval]
  rw [Bound.compose]
  change sumTo funY n≤p.eval m+p.eval m*(Q*5+6)+2 ∧ Exec _ _ _ _ (p.eval m+p.eval m*(Q*5+6)+2)
  have d' : n≤p.eval m := β
  have g' := Nat.mul_le_mul d' (show Q≤Q*5+6 by omega)
  have h' := Nat.mul_le_mul_right (Q*5+6) d'
  exact ⟨by omega,(f'.seq run).mono (by omega)⟩

theorem Impl.mul (a : Impl f) (b : Impl g) :
    Impl (fun x y => f x y*g x y) :=
  (a.sum b.lift).congr fun x y => by
    change sumTo (fun _ => g x y) (f x y)=_
    simp [sumTo]

end Counter

end
end Twin.Poly
