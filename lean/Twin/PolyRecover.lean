import Twin.PolyAgreement

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

theorem paste {I : Type} {d : ℕ} (a b : I → ℕ) (h : ∀ i, b i ≤ d)
    (e : ∀ i j, a i=a j → b i=b j) :
    ∃ w : ℕ → ℕ, (∀ k, w k ≤ d) ∧ ∀ i, w (a i) = b i := by
  classical
  let w := fun k => if g : ∃ i, a i=k then b g.choose else 0
  refine ⟨w,?_,?_⟩
  · intro k
    unfold w
    split
    · exact h _
    exact Nat.zero_le _
  intro i
  have g : ∃ j, a j=a i := ⟨i,rfl⟩
  exact (dif_pos g).trans (e _ _ g.choose_spec)

namespace Check
variable {r : ℕ} (L : Check D r) (x : D)

theorem from_bucket (t : Fin (L.rows x)) (i : Fin (L.nodes x))
    (e : L.bucket x i=t.succ) : i.val≠0 ∧ L.row x i.val=t.val := by
  have g := congrArg Fin.val e
  change L.color x i.val=t.val+1 at g
  unfold color at g
  split at g <;> omega

theorem sound (a : (L.graph x).Independent (L.rows x+1)) : L.accept x := by
  obtain ⟨p,f,g⟩ := (L.selector x).mp a
  let z := fun i : Fin (L.rows x) => (p i.succ).val
  have y (i : Fin (L.rows x)) : z i≠0 ∧ L.row x (z i)=i.val :=
    L.from_bucket x i _ (f _)
  have b (i : Fin (L.rows x)) : L.valid x (z i) :=
    (g i.succ 0 (Fin.succ_ne_zero _)).2.1
  have c (i j : Fin (L.rows x)) : L.agrees x (z i) (z j) := by
    by_cases u : i=j
    · subst j
      exact (b i (y i).1).2
    exact (g i.succ j.succ (fun e => u (Fin.succ_injective _ e))).2.2.2 (y i).1 (y j).1
  let read := fun q : Fin (L.rows x) × Fin r => L.link x (z q.1) q.2
  let val := fun q : Fin (L.rows x) × Fin r => L.answer x (z q.1) q.2
  obtain ⟨w,h,v⟩ := paste read val (fun _ => L.answer_le x _ _)
    (fun i j => c i.1 j.1 i.2 j.2)
  refine ⟨w,h,?_⟩
  intro t
  have u := (b t (y t).1).1
  rw [(y t).2] at u
  have e : (fun j => w (L.addr x t.val j))=L.answer x (z t) := by
    funext j
    have q := v (t,j)
    simp only [read,val,link,(y t).2] at q
    exact q
  rw [e]
  exact u

theorem accepts_iff : L.accept x ↔ (L.graph x).Independent (L.rows x+1) :=
  ⟨L.complete x,L.sound x⟩
end Check

end
end Twin.Poly

