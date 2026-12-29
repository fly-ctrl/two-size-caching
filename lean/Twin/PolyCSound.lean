import Twin.PolyCGuessing

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

open TM
variable {c : Cmd} {x : Data} {g : ℕ → Bool} {k : ℕ} {e : Config}

theorem from_front (h : e.state∈(machine c true).final) (n : ℕ)
    (w : Walk (machine c true) (front c x g k) e n) :
    ∃ b m, Walk (machine c true) (firstPC c ⟨x,b⟩) e m := by
  induction n generalizing k g with
  | zero =>
    cases w
    have y := ((engine c true).accept .guess (reel c ⟨x,g⟩ init) k).mp h
    contradiction
  | succ n ih =>
    cases w with
    | cons d w =>
      rcases (guess_steps _ _ _ _ _).mp d with rfl|⟨b,rfl⟩
      · exact ⟨g,(back true ⟨x,g⟩ init (entry c) k).2 e _ h w⟩
      exact ih w

theorem from_machine (h : e.state∈(machine c true).final)
    (w : Walk (machine c true) ((machine c true).first x) e k) :
    ∃ b m, Walk (machine c true) (firstPC c ⟨x,b⟩) e m := by
  obtain ⟨n,p⟩ := (booting c true x).2 e k h w
  exact from_front (g:=fun _ => false) (k:=0) h n p

theorem report {s : Store} {n : ℕ} (a : Exec ⟨x,g⟩ c init s n)
    (h : e.state∈(machine c true).final)
    (w : Walk (machine c true) (firstPC c ⟨x,g⟩) e k) : s.reg 0=0 := by
  have f := (verified true _ a).seq (last c true _ s)
  obtain ⟨_,d⟩ := f.2 e k h w
  have v := terminal d
  exact (state_iff _ _ _).mp (v ▸ h)

theorem sound {A : Language} {t : Term} {p : Bound}
    (f : ∀ x : Input, Exec x c init (init.set 0 (t.val (oracle x))) (p.eval x.data.length))
    (r : ∀ x, A x ↔ ∃ g, t.val (oracle ⟨x,g⟩)=0) (y : (machine c true).accepts x k) :
    A x := by
  obtain ⟨e,⟨m,_,w⟩,h⟩ := accepts_iff.mp y
  obtain ⟨b,u,s⟩ := from_machine h w
  have z := report (f ⟨x,b⟩) h s
  exact (r x).mpr ⟨b,by simpa using z⟩

end Counter

end
end Twin.Poly
