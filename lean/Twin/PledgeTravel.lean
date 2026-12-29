import Twin.PledgeRun

namespace Twin.Pledge
open Finset Capsule Row
section

open Line Poly
variable {I J : Type} [Fintype I] [Fintype J] {L : Line I} {U : Line J} {p : I ≃ J}
    {s : Spec} {Z C : ℕ} {w : L.Word s} {q : I → Bool} {d : I → ℕ}

theorem move (a : Match L U p) (g : executes w C q d) :
    executes (a.word w) C (q ∘ p.symm) (d ∘ p.symm) := by
  have m := Relay.letters a w
  have eq (t : ℕ) (i : I) : U.retain (q ∘ p.symm) t (p i)=L.retain q t i := by
    simp only [retain,unL,unR,a.slot,Function.comp_apply,Equiv.symm_apply_apply]
    exact if_congr Iff.rfl rfl rfl
  intro b
  obtain ⟨y,r,_,l⟩ := m.lift_bill s (g b).1
  have e : y=U.retain (q ∘ p.symm) := by
    funext t j
    obtain ⟨i,rfl⟩ := p.surjective j
    exact (l t i).trans (eq t i).symm
  subst y
  exact ⟨r,Relay.positions m (g b).2 eq⟩

theorem equal_value (a : Match L U p) (s : Spec) (q : I → Bool) :
    U.value s (q ∘ p.symm)=L.value s q := by
  unfold Line.value
  rw [← p.sum_comp]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,a.size]

def token (b : Bool) (d : ℕ) := 2*d+b.toNat
def kept {n} (t : List ℕ) (i : Fin n) := decide (cell t i.val%2=1)
def home {n} (t : List ℕ) (i : Fin n) := cell t i.val/2

def roll (c : Number I) (q : I → Bool) (d : I → ℕ) := c.list (fun i => token (q i) (d i))

theorem recovered (c : Number I) (q : I → Bool) (d : I → ℕ) (C Z : ℕ) :
    let p := Relay.order c L C Z
    let e := roll c q d
    e.length = (Poly.sheet c L C Z).n ∧ kept e=q ∘ p.symm ∧ home e=d ∘ p.symm := by
  let r := Relay.order c L C Z
  have h (i : I) : cell (roll c q d) (r i).val=token (q i) (d i) := by
    change cell (roll c q d) (c.bij i).val=_
    rw [roll,Number.list_eq,cell_of,Equiv.symm_apply_apply]
  refine ⟨by rw [roll,Number.list_eq,List.length_ofFn,Relay.numbered_len c L C Z],?_,?_⟩
  · funext j
    obtain ⟨i,rfl⟩ := r.surjective j
    change decide (cell (roll c q d) (r i).val%2=1)=q (r.symm (r i))
    rw [h,r.symm_apply_apply]
    cases q i <;> simp [token]
  funext j
  obtain ⟨i,rfl⟩ := r.surjective j
  change cell (roll c q d) (r i).val/2=d (r.symm (r i))
  rw [h,r.symm_apply_apply,token]
  have := Bool.toNat_le (q i)
  omega

end
end Twin.Pledge

