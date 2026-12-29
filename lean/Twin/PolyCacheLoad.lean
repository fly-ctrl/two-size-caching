import Twin.PolyValid

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

def File.held (F : File) (t i : ℕ) :=
  (∃ j : Fin F.m, j.val≤t ∧ F.sym j.val=i) ∧ (∃ j : Fin F.m, t<j.val ∧ F.sym j.val=i)
instance (F : File) (t i : ℕ) : Decidable (F.held t i) := by
  unfold File.held
  infer_instance

def File.usage (F : File) (b : Bool) (t i : ℕ) (u : Bool) :=
  if (b=true ∧ i=F.sym t) ∨ (F.held t i ∧ u=true) then F.size i else 0

theorem Reader.held {F : D → File} (a : Reader R F) {p : D' → D} (h : View R S p)
    {t i : D' → ℕ} (b : Easy S t) (d : Easy S i) :
    Fast S (fun x => (F (p x)).held (t x) (i x)) := by
  unfold File.held
  apply Fast.and
  · apply (h a.m).any
    intro T V q v j e
    exact (e.le (v b)).and ((a.sym (h.thenView v) e).eq (v d))
  apply (h a.m).any
  intro T V q v j e
  exact ((v b).lt e).and ((a.sym (h.thenView v) e).eq (v d))

theorem Reader.usage {F : D → File} (a : Reader R F) (f : Bool) {p : D' → D}
    (h : View R S p) {t i : D' → ℕ} (b : Easy S t) (d : Easy S i) (u : Bool) :
    Easy S (fun x => (F (p x)).usage f (t x) (i x) u) :=
  (((test S (f=true)).and (d.eq (a.sym h b))).or
    ((a.held h b d).and (test S (u=true)))).ite (a.size h d) (num _ 0)

open Line
variable {F : File} {s : Spec} {L : Line (Fin F.n)} {w : L.Word s}
def Mirror (F : File) {L : Line (Fin F.n)} (w : L.Word s) :=
  ∃ g : F.W.Ok, w.input.Same (F.W.input g) (Equiv.refl _)

theorem Mirror.of_twice (h : F.W.Twice s) :
    ∃ (L : Line (Fin F.n)) (w : L.Word s), Mirror F w := by
  obtain ⟨g,q⟩ := h
  obtain ⟨A,c,e⟩ := q.represent
  refine ⟨A,c,g,?_⟩
  rw [e]
  exact ⟨rfl,fun _ => rfl,fun u t a => congrArg _ (Fin.ext a.symm)⟩

theorem Mirror.len (a : Mirror F w) : length (Fin F.n)=F.m := a.choose_spec.length
theorem Mirror.size (a : Mirror F w) (i : Fin F.n) : F.size i.val=L.size i :=
  (cell_get _ i).trans (a.choose_spec.sizes i)

theorem Mirror.entry (a : Mirror F w) (e : Fin F.n × Bool) :
    F.sym (L.atTime e)=e.1.val := by
  have g : L.atTime e<F.m := (w.bound e).trans_eq a.len
  have c := a.choose_spec.atSlot (w.slot e) ⟨_,g⟩ rfl
  refine (sym_get F a.choose ⟨_,g⟩).trans ?_
  exact congrArg Fin.val (c.trans (w.req_slot e.1 e.2))

theorem Mirror.at (a : Mirror F w) (t : Fin F.m) (i : Fin F.n)
    (e : F.sym t.val=i.val) : t.val=L.l i ∨ t.val=L.r i := by
  obtain ⟨j,k,_⟩ := w.covers t.val (t.isLt.trans_eq a.len.symm)
  have z : j.1=i := Fin.ext ((a.entry j).symm.trans (k ▸ e))
  obtain ⟨u,b⟩ := j
  change u=i at z
  subst u
  cases b
  · exact Or.inl k.symm
  exact Or.inr k.symm

theorem Mirror.live (a : Mirror F w) (t : ℕ) (i : Fin F.n) :
    F.held t i.val ↔ L.active t i := by
  constructor
  · rintro ⟨⟨j,h,p⟩,⟨k,l,q⟩⟩
    have := a.at j i p
    have := a.at k i q
    have := w.order i
    unfold active
    omega
  rintro ⟨h,g⟩
  exact ⟨⟨⟨_,(w.bound (i,false)).trans_eq a.len⟩,h,a.entry _⟩,
    ⟨⟨_,(w.bound (i,true)).trans_eq a.len⟩,g,a.entry _⟩⟩

end
end Twin.Poly
