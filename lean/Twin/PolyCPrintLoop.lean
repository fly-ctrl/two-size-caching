import Twin.PolyCPrintStep

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

theorem output (t : Term) :
    ∃ (c : Cmd) (p : Bound), ∀ (x : Input) (m n i : ℕ),
      x.data.length≤m → i<n → n≤m →
      Exec x (writeBody c) (phase (digit t x) n (i+1)) (phase (digit t x) n i)
        (p.eval m*3+7) := by
  obtain ⟨c,p,f⟩ := printDigit t
  refine ⟨c,p,fun x m n i g h k => ?_⟩
  let b := digit t x
  have a := pre_empty b n i
  have u := f x _ m a g (by rw [pre_top]; omega)
  rw [pre_top] at u
  obtain ⟨e,v⟩ := u
  have y := v.seq (pick_spec x _ (a _ le_rfl) _)
  change Exec x _ _ ((pre b n i).put 0 (b i)) _ at y
  rw [oneOutput b h] at y
  exact ((scratch x b _ _).seq y).mono (by omega)

theorem printAll (t : Term) :
    ∃ (c : Cmd) (p : Bound), ∀ (x : Input) (m n : ℕ),
      x.data.length≤m → n≤m →
      Exec x (printer c) (init.set 0 n) ⟨fun _ => 0,ink (digit t x) n⟩
        (n*(p.eval m*3+8)+1) := by
  obtain ⟨c,p,f⟩ := output t
  refine ⟨c,p,fun x m n g k => ?_⟩
  let b := digit t x
  have y (l : ℕ) (a : l≤n) : Exec x (printer c) (phase b n l) (phase b n 0)
      (l*(p.eval m*3+8)+1) := by
    induction l with
    | zero =>
      rw [Nat.zero_mul,Nat.zero_add]
      apply Exec.done
      simp [Test.eval,phase]
    | succ i ih =>
      have l := f x m n i g a k
      rw [Nat.succ_mul]
      unfold printer at *
      refine (Exec.more ?_ l (ih (by omega))).mono (by omega)
      simp [Test.eval,phase]
  simpa only [phase_start,phase_end] using y n le_rfl

theorem emitted (P : Program) (x : Input) :
    ink (digit P.digit x) (P.size.val (plain x))=fun i => (P.emit x.data)[i]? := by
  funext i
  rw [Program.emit,List.getElem?_ofFn]
  unfold ink plain
  by_cases b : i<P.size.val (tape x.data)
  · rw [if_pos b,dif_pos b]; rfl
  rw [if_neg b,dif_neg b]

def result (u : Data) : Store := ⟨fun _ => 0,fun i => u[i]?⟩

theorem writeRun (P : Program) : ∃ (c : Cmd) (p : Bound), ∀ x : Input,
    Exec x c init (result (P.emit x.data)) (p.eval x.data.length) := by
  obtain ⟨c,p,f⟩ := printLen P.size
  obtain ⟨d,q,g⟩ := printAll P.digit
  refine ⟨.seq c (printer d),p + p * (((Bound.scale+p).plug q)* .fixed 3+ .fixed 8)
    + .fixed 2,?_⟩
  intro x
  obtain ⟨u,v⟩ := f x
  let n := x.data.length
  have y := g x (n+p.eval n) _ (Nat.le_add_right _ _) (u.trans (Nat.le_add_left _ _))
  rw [emitted] at y
  refine (v.seq y).mono ?_
  simp only [Bound.compose,Bound.eval]
  have := Nat.mul_le_mul_right (q.eval (n+p.eval n)*3+8) u
  unfold n at *
  omega

end Counter

end
end Twin.Poly
