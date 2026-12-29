import Twin.PaceFastMoves

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace Desk

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

theorem finitely {I : Type} (s : Finset I) {P : D → I → Prop}
    (h : ∀ i, Fast R (fun x => P x i)) : Fast R (fun x => ∃ i ∈ s, P x i) := by
  have g := someOf (I:={i // i∈s}) (P:=fun x i => P x i.val) (fun i => h i.val)
  exact g.congr fun _ => by simp

namespace Machine
variable (M : Machine)

theorem initial : HeadFast R (fun _ => M.startHead) :=
  ⟨num _ _,num _ _,num _ _,num _ _⟩
variable {a b : D → Box} {p : D → Seed} (v : View Seed.env R p)
include v

theorem ready (e : BoxFast R a) {t : D → ℕ} (h : Easy R t) :
    Fast R (fun x => M.single (p x) (t x) (a x)) := by
  have r : Fast R (fun x => (a x).info.state∈M.accept) :=
    (finitely M.accept.toFinset (P:=fun x i => (a x).info.state=i)
      (fun _ => e.info.state.eq (num _ _))).congr fun _ => by simp
  exact (e.info.ip.le (v Seed.len)).and ((e.info.port.tile.lt (v Seed.blocks)).and
    ((h.zero.imp ((e.info.eq M.initial).and e.data.zero)).and
      ((h.eq (v Seed.clock)).imp r)))

theorem running (e : BoxFast R a) (g : BoxFast R b) :
    Fast R (fun x => M.active (p x) (a x) (b x)) :=
  (g.eq e).or ((finitely M.rules.toFinset (fun r => transfer v e g r)).congr
    fun _ => by simp)

theorem links (e : BoxFast R a) (g : BoxFast R b) {i : D → ℕ} (u : Easy R i) :
    Fast R (fun x => M.link (p x) (i x) (a x) (b x)) :=
  ((u.eq e.info.port.tile).imp (M.running v e g)).and
    ((u.ne e.info.port.tile).imp (g.data.eq e.data))
omit v

theorem readable : Readable Seed.env M.tableau := by
  refine ⟨Seed.blocks,Seed.major M,Seed.clock,?_,?_,?_⟩
  · intro T V p h t i z e _ m
    exact M.ready h (getBox h m) e
  · intro T V p h t i z j y _ _ k _ l
    exact (getBox h k).info.eq (getBox h l).info
  intro T V p h t i z j y _ e k f l
  exact (e.eq f).imp (M.links h (getBox h k) (getBox h l) e)

theorem file (s : Spec) (w : Want) :
    Translates Seed.encode M.success s w (fun x => 4*x.K*s.L+extra s w) :=
  (M.readable.compile s w Seed.many Seed.long).congr M.correct

end Machine

end Desk

end
end Twin.Pace
