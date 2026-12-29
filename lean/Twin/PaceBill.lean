import Twin.PaceAddress

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace RAM

namespace Code
variable (p : Code) (x : Data)
def setup := p.words.cost (tape x)+p.limit.cost (tape x)+p.turns.cost (tape x)
def base := p.words.estimate+p.limit.estimate+p.turns.estimate
def norm := Bound.scale+Bound.fixed 1+p.base
def resources := p.norm+(p.norm.plug (p.addr.estimate+p.peer.estimate+p.guard.estimate))

theorem boot : p.setup x ≤ p.base.eval (x.length+1) :=
  Nat.add_le_add (Nat.add_le_add (p.words.cost_le _ _ (small x))
    (p.limit.cost_le _ _ (small x))) (p.turns.cost_le _ _ (small x))

theorem magnitude :
    x.length+1≤p.norm.eval (x.length+1) ∧
    p.setup x≤p.norm.eval (x.length+1) ∧
    (p.device x).words≤p.norm.eval (x.length+1) ∧
    (p.device x).limit≤p.norm.eval (x.length+1) ∧
    (p.device x).turns≤p.norm.eval (x.length+1) := by
  have e := p.boot x
  have g := p.words.le_cost (tape x)
  have h := p.limit.le_cost (tape x)
  have i := p.turns.le_cost (tape x)
  unfold setup at e
  simp only [norm,Bound.add_eq,Bound.eval,device,setup]
  omega

def invoke (v : Call) :=
  p.addr.cost ((ask v.t v.r).env x) + p.peer.cost ((ask v.t v.r).env x) +
  p.guard.cost (v.env x)

def valid (v : Call) :=
  v.t < (p.device x).turns ∧ v.r < (p.device x).limit ∧ v.a < (p.device x).limit ∧
    v.b < (p.device x).limit ∧ v.s < (p.device x).limit ∧ v.z < (p.device x).limit

theorem fits {v : Call} (h : p.valid x v) :
    (v.env x).small (p.norm.eval (x.length+1)) ∧
    ((ask v.t v.r).env x).small (p.norm.eval (x.length+1)) := by
  obtain ⟨t,r,a,b,s,z⟩ := h
  obtain ⟨u,_,_,w,m⟩ := p.magnitude x
  constructor <;> intro i <;> refine ⟨((small x i).1.trans u),?_⟩ <;>
    rcases i with (_|_|_|_|_|_|_) <;>
    simp only [Call.env,Call.lookup,ask] <;> omega

theorem bill (v : Call) (h : p.valid x v) :
    p.invoke x v≤p.resources.eval (x.length+1) := by
  obtain ⟨j,k⟩ := p.fits x h
  rw [resources,Bound.add_eq,Bound.compose]
  exact le_trans (Nat.add_le_add (Nat.add_le_add (p.addr.cost_le _ _ k) (p.peer.cost_le _ _ k))
    (p.guard.cost_le _ _ j)) (Nat.le_add_left _ _)

def bounded (d : ℕ) :=
  p.setup x≤horizon x d ∧ (p.device x).words≤horizon x d ∧
  (p.device x).limit≤horizon x d ∧ (p.device x).turns≤horizon x d ∧
  ∀ v, p.valid x v → p.invoke x v≤horizon x d

theorem polynomial : ∃ d, ∀ x, p.bounded x d := by
  obtain ⟨d,e⟩ := p.resources.power
  refine ⟨d,fun x => ?_⟩
  have k : p.resources.eval (x.length+1) ≤ horizon x d := e _
  have y : p.norm.eval (x.length+1)≤horizon x d :=
    (Nat.le_add_right _ _).trans k
  obtain ⟨_,u,w,l,t⟩ := p.magnitude x
  exact ⟨u.trans y,w.trans y,l.trans y,t.trans y,fun v h => (p.bill x v h).trans k⟩
end Code

end RAM

end
end Twin.Pace

