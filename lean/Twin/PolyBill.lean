import Twin.PolyCacheLoad

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

open Line

variable {F : File} {s : Spec} {L : Line (Fin F.n)} {w : L.Word s}

theorem Mirror.cap (a : Mirror F w) (b : Bool) (p : Fin F.n → Bool) :
    L.Possible b p F.C ↔
      ∀ t : Fin F.m, (∑ i, F.usage b t.val i.val (p i))≤F.C := by
  have e (d : Fin F.n × Bool) :
      L.service b p d=(∑ i, F.usage b (L.atTime d) i.val (p i)) := by
    classical
    unfold Line.service File.usage
    apply sum_congr rfl
    intro i _
    simp only [a.size,a.entry,a.live,← Fin.ext_iff]
    split_ifs <;> rfl
  constructor
  · intro g t
    obtain ⟨d,y,_⟩ := w.covers t.val (t.isLt.trans_eq a.len.symm)
    rw [← y,← e]
    exact g d
  intro g d
  rw [e]
  exact g ⟨_,(w.bound d).trans_eq a.len⟩

theorem Mirror.iff (a : Mirror F w) (b : Bool) :
    F.W.CacheYes s b F.C F.Z ↔
      ∃ p : Fin F.n → Bool, 2*F.fees s-F.Z ≤ (∑ i, if p i then s.fee (F.size i.val) else 0) ∧
        ∀ t : Fin F.m, (∑ i, F.usage b t.val i.val (p i))≤F.C := by
  have c : F.W.CacheYes s b F.C F.Z ↔ w.input.CacheYes s b F.C F.Z := by
    constructor
    · rintro ⟨_,h⟩
      exact a.choose_spec.symm.push h
    exact fun h => ⟨_,a.choose_spec.push h⟩
  simp only [File.fees,a.size,← a.cap]
  rw [c]
  change _ ↔ ∃ p, 2*L.allFees s-F.Z≤L.value s p ∧ _
  constructor
  · rintro ⟨x,g,h⟩
    have := w.bill g
    exact ⟨L.hits x,by omega,w.project g⟩
  rintro ⟨p,y,z⟩
  have g := w.inject z
  have d := w.bill g
  rw [w.hits_retain] at d
  exact ⟨_,g,by omega⟩

end
end Twin.Poly
