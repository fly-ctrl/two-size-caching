import Twin.RelayService

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {F : File} {s : Spec} {b : Bool} {w : ℕ → ℕ}

def history (F : File) (b : Bool) (w : ℕ → ℕ) :=
  (∀ i : Fin F.n,¬mark F w 0 i.val) ∧
  (∀ (t : Fin F.m) (i : Fin F.n),mark F w (t.val+1) i.val →
    i.val=F.sym t.val ∨ mark F w t.val i.val) ∧
  ∀ t : Fin F.m,volume F b w t.val≤F.C

theorem history_iff (h : F.W.Ok) :
    history F b w ↔ (F.W.input h).Run b F.C (status F w) := by
  have g (i : Fin F.n) (t : Fin F.m) :
      i.val=F.sym t.val ↔ i=(F.W.input h).req t := by
    rw [sym_get F h]
    exact Fin.ext_iff.symm
  simp only [history,holding,g,volume_eq h,Bool.not_eq_true]
  exact ⟨fun ⟨q,v,y⟩ => ⟨q,v,y⟩,fun u => ⟨u.empty,u.grow,u.space⟩⟩

def packing (F : File) (b : Bool) (w : ℕ → ℕ) :=
  (∀ (t : Fin F.m) (i : Fin F.n),ask F b w t.val i.val →
      F.size i.val ∣ w i.val ∧ w i.val+F.size i.val≤F.C) ∧
  ∀ (t : Fin F.m) (i j : Fin F.n),i.val≠j.val →
    ask F b w t.val i.val → ask F b w t.val j.val →
    Apart (w i.val) (F.size i.val) (w j.val) (F.size j.val)

theorem packing_iff (h : F.W.Ok) :
    packing F b w ↔ (F.W.input h).Places b (status F w) F.C (address F w) := by
  simp only [packing,at_service h,size_get,Ne,← Fin.ext_iff]
  rfl

def inspect (F : File) (s : Spec) (b : Bool) (w : ℕ → ℕ) :=
  history F b w ∧ packing F b w ∧ total F s w ≤ F.Z

theorem verify (h : F.W.Ok) : (F.W.input h).Static s b F.C F.Z ↔
    ∃ w,(∀ i,w i≤F.C+1) ∧ inspect F s b w := by
  simp only [inspect,history_iff h,packing_iff h,total_eq h]
  constructor
  · rintro ⟨x,d,q,v,l⟩
    exact ⟨packed F x d,packed_le _ _,by rw [unpack_status (F:=F) x d];exact ⟨q,locations x d h v,l⟩⟩
  rintro ⟨w,_,a,c,e⟩
  exact ⟨_,_,a,c,e⟩

end
end Twin.Relay
