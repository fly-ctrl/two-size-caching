import Twin.PolyCSound

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Counter

def cost (p : Bound) := p*(p* .fixed 2+ .fixed 4)+ .fixed 1

theorem cost_eq (p : Bound) (n : ℕ) :
    (cost p).eval n=p.eval n*(p.eval n*2+4)+1 := rfl

theorem accept {c : Cmd} {s : Store} {p : Bound} {x : Data} {g : ℕ → Bool} {k : ℕ}
    (h : Exec ⟨x,clip g k⟩ c init s (p.eval x.length)) (a : s.reg 0=0) :
    (machine c true).accepts x (k*2+3+(cost p).eval x.length) := by
  have f := (verified true _ h).seq (last _ true _ _)
  exact accepts_iff.mpr ⟨_,(guess_reach c x g k).seq f.1,(state_iff _ _ _).mpr a⟩

theorem local_to_tm {A : Language} (a : LocalNP A) : TM.NP A := by
  obtain ⟨t,c,p,f,r,b⟩ := witness a
  let z := reach t * Bound.fixed 2 + Bound.fixed 3 + cost p
  obtain ⟨d,h⟩ := z.power
  refine ⟨machine c true,d,fun x => ⟨fun v => ?_,sound f r⟩⟩
  obtain ⟨g,e⟩ := b x v
  apply TM.padded _ _ _ _ (h x.length)
  exact accept (p:=p) (f ⟨x,clip g ((reach t).eval x.length)⟩) (by rw [Store.get,e])

theorem canonical (A : Language) : TM.NP A ↔ LocalNP A :=
  ⟨TM.local_np,local_to_tm⟩

theorem target (s : Spec) (w : Want) : TM.NP (w.language s) :=
  local_to_tm (complete s w).1

end Counter

end
end Twin.Poly
