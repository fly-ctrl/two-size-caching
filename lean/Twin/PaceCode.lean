import Twin.PaceAccess

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace RAM

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

/-- On calls for the two address terms only t and r are available.
The transition term uses them and four additional digit fields. -/
structure Call where
  t : ℕ
  r : ℕ
  a : ℕ
  b : ℕ
  s : ℕ
  z : ℕ

def Call.lookup (v : Call) : ℕ → ℕ
  | 0 => v.t
  | 1 => v.r
  | 2 => v.a
  | 3 => v.b
  | 4 => v.s
  | 5 => v.z
  | _ => 0
def Call.env (v : Call) (x : Data) : Env := ⟨(tape x).input,v.lookup⟩
def ask (t r : ℕ) : Call := ⟨t,r,0,0,0,0⟩

structure Code where
  words : Term
  limit : Term
  turns : Term
  addr : Term
  peer : Term
  guard : Term

def Code.device (p : Code) (x : Data) : Device where
  words := p.words.val (tape x)
  limit := p.limit.val (tape x)
  turns := p.turns.val (tape x)
  addr t r := p.addr.val ((ask t r).env x)
  peer t r := p.peer.val ((ask t r).env x)
  test t r a b s z := p.guard.val ((Call.mk t r a b s z).env x)=0

variable {enc : D → Data}
def extended (enc : D → Data) (x : D × Call) := x.2.env (enc x.1)
theorem var (enc : D → Data) (j : ℕ) :
    Easy (extended enc) (fun x => x.2.lookup j) := ⟨.var j,fun _ => rfl⟩
theorem env_view (enc : D → Data) : View (byte enc) (extended enc) Prod.fst := by
  refine ⟨fun _ => rfl,?_⟩
  rintro f ⟨e,h⟩
  have k := Counter.same_input (R:=extended enc) (p:=fun x => enc x.1) (fun _ => rfl)
  exact (k (show Easy tape (fun x => e.val (tape x)) from ⟨e,fun _ => rfl⟩)).congr
    (fun x => h x.1)

theorem concrete {m : D → Device} (e : Accessible (byte enc) m) :
    ∃ p : Code, ∀ x, p.device (enc x)=m x := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,f,g,w⟩ := e
  have v := env_view enc
  obtain ⟨j,hj⟩ := f v (var enc 0) (var enc 1)
  obtain ⟨k,hk⟩ := g v (var enc 0) (var enc 1)
  obtain ⟨l,hl⟩ := w v (var enc 0) (var enc 1) (var enc 2) (var enc 3) (var enc 4) (var enc 5)
  refine ⟨⟨a,b,c,j,k,l⟩,fun x => ?_⟩
  have e₁ : (fun t r => j.val ((ask t r).env (enc x)))=(m x).addr :=
    funext fun t => funext fun r => hj (x,ask t r)
  have e₂ : (fun t r => k.val ((ask t r).env (enc x)))=(m x).peer :=
    funext fun t => funext fun r => hk (x,ask t r)
  have e₃ : (fun t r u y s z => l.val ((Call.mk t r u y s z).env (enc x))=0)=(m x).test :=
    funext fun t => funext fun r => funext fun u => funext fun y => funext fun s =>
      funext fun z => propext (hl (x,⟨t,r,u,y,s,z⟩))
  simp only [Code.device,e₁,e₂,e₃]
  unfold byte at ha hb hc
  rw [ha,hb,hc]

end RAM

end
end Twin.Pace
