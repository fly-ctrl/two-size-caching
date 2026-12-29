import Twin.PaceParameter

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace RAM

variable {K : Data → ℕ} {A : Language}

theorem recognizes {p : ℕ → Data} {g : Data → Scheme}
    (e : Supply p) (u : Readable (byte (loaded p K)) g)
    (v : ∀ x, 0<(g x).lanes ∧ 2*(g x).lanes≤budget p (K x) ∧ (A x ↔ (g x).yes)) :
    XNLP K A := by
  obtain ⟨c,h⟩ := concrete (Scan.access u)
  refine ⟨p,c,e,?_⟩
  intro x
  obtain ⟨b,l,r⟩ := v x
  dsimp only
  rw [h x]
  exact ⟨Nat.mul_pos (by decide) b,l,Scan.running _ b,r.trans (Scan.correct b)⟩

def capacity (x : Data) := (decode x).C

theorem member (s : Spec) (w : Want) : XNLP capacity (w.language s) := by
  obtain ⟨g,u,v⟩ := upper s w
  refine recognizes (g:=g) empty_supply u ?_
  intro x
  obtain ⟨l,b,_,e⟩ := v x
  rw [←l] at b
  exact ⟨b,by rw [l];exact le_rfl,e⟩

theorem hardness (u : XNLP K A) (s : Spec) (w : Want) :
    Maps K A (w.language s) capacity (4*s.L) (extra s w) := by
  obtain ⟨p,c,e,h⟩ := u
  have q := compile (access c (loaded p K)) s w (fun x => (h x).1)
    (fun x => (h x).2.2.1)
  obtain ⟨P,t,d,b⟩ := q
  refine ⟨p,P,t,d,e,fun x => ⟨(b x).1,(h x).2.2.2.trans (b x).2.1,?_⟩⟩
  dsimp only [capacity]
  rw [(b x).2.2.2]
  dsimp only
  rw [mul_comm 4,mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (h x).2.1) _

theorem all (s : Spec) (w : Want) :
    Complete capacity (w.language s) (4*s.L) (extra s w) :=
  ⟨member s w,fun _ _ u => hardness u s w⟩

theorem one_two (u v : ℕ) (hu : 0<u) (hv : 0<v) (w : Want) :
    Complete capacity (w.language (Reduction.oneTwo u v hu hv)) 8
      (extra (Reduction.oneTwo u v hu hv) w) := by
  have e : 4*(Reduction.oneTwo u v hu hv).L=8 := by
    change 4*Nat.lcm 1 2=8
    decide
  rw [←e]
  exact all _ _

end RAM

end
end Twin.Pace
