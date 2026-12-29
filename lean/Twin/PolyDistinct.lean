import Twin.PolyLegal

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

def File.endpt (F : File) (b : Bool) (i : ℕ) := F.sym (if b then F.n+i else i)
def File.clean (F : File) :=
  (∀ i : Fin F.n, F.endpt false i.val<F.endpt true i.val ∧ F.endpt true i.val<F.n*2) ∧
  (∀ i j : Fin F.n, ∀ b c : Bool, F.endpt b i.val=F.endpt c j.val →
    i.val=j.val ∧ b=c)

theorem clean_iff (F : File) (s : Spec) :
    F.line.Word s ↔ F.clean ∧ ∀ i : Fin F.n, s.size (F.size i.val) := by
  have k : Line.length (Fin F.n)=F.n*2 := by simp [Line.length]
  constructor
  · intro w
    refine ⟨⟨fun i => ⟨w.order i,?_⟩,?_⟩,fun i => by rw [size_get]; exact w.sizes i⟩
    · rw [← k]
      exact w.bound (i,true)
    intro i j b c e
    have h := w.unique (a₁:=(i,b)) (a₂:=(j,c)) e
    exact ⟨congrArg (fun p => p.1.val) h,congrArg Prod.snd h⟩
  rintro ⟨⟨a,b⟩,p⟩
  refine ⟨fun i => (a i).1,?_,?_,fun i => by rw [← size_get]; exact p i⟩
  · rintro ⟨i,c⟩
    rw [k]
    cases c
    · exact (a i).1.trans (a i).2
    exact (a i).2
  rintro ⟨i,u⟩ ⟨j,v⟩ e
  have h := b i j u v e
  exact Prod.ext (Fin.ext h.1) h.2

variable {F : D → File} {p : D' → D} {i : D' → ℕ}

theorem Reader.endpt (a : Reader R F) (h : View R S p) (b : Bool) (e : Easy S i) :
    Easy S (fun x => (F (p x)).endpt b (i x)) :=
  a.sym h ((test S (b=true)).ite ((h a.n).add e) e)

theorem Reader.clean (a : Reader R F) : Fast R (fun x => (F x).clean) := by
  unfold File.clean
  apply Fast.and
  · apply a.n.all
    intro T V p h i e
    have l := a.endpt h false e
    have k := a.endpt h true e
    exact (l.lt k).and (k.lt ((h a.n).mul (num _ 2)))
  apply a.n.all
  intro T V p h i e
  apply (h a.n).all
  intro T' V' p' v j f
  apply every
  intro b
  apply every
  intro c
  exact ((v (a.endpt h b e)).eq (a.endpt (h.thenView v) c f)).imp
    (((v e).eq f).and (test V' (b=c)))

theorem Reader.word (a : Reader R F) (s : Spec) :
    Fast R (fun x => (F x).line.Word s) :=
  (a.clean.and (a.sizes s)).congr fun _ => (clean_iff _ _).symm

end
end Twin.Poly

