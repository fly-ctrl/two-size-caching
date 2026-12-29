import Twin.PolyDistinct

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

def File.busy (F : File) (t i : ℕ) := F.endpt false i≤t ∧ t<F.endpt true i
instance (F : File) (t i : ℕ) : Decidable (F.busy t i) := by
  unfold File.busy
  infer_instance

def File.use (F : File) (t i : ℕ) (b : Bool) :=
  if b then if F.busy t i then F.size i else 0 else 0

theorem use_eq (F : File) (p : Fin F.n → Bool) (t : ℕ) :
    (∑ i, F.use t i.val (p i))=F.line.useAt p t := by
  simp only [File.use,size_get]
  rfl

theorem cuts (F : File) (p : Fin F.n → Bool) {s : Spec} (w : F.line.Word s) :
    F.line.Fits p F.C ↔ ∀ t : Fin (F.n*2), (∑ i, F.use t.val i.val (p i))≤F.C := by
  constructor
  · intro h t
    rw [use_eq]
    exact h _
  intro h t
  by_cases b : t<F.n*2
  · rw [← use_eq]
    exact h ⟨t,b⟩
  have u (i : Fin F.n) : ¬ F.line.active t i := by
    have a := ((clean_iff F s).mp w).1.1 i
    exact fun v => b (v.2.trans a.2)
  simp [Line.useAt,u]

def lanes (s : Spec) : Grid Data where
  legal x := (decode x).code=x ∧ (decode x).full s ∧
    (decode x).m=(decode x).n*2 ∧ (decode x).line.Word s
  width x := (decode x).n
  slots x := (decode x).n*2
  cap x := (decode x).C
  target x := (decode x).Z
  profit x i := s.fee ((decode x).size i)
  load x := (decode x).use

theorem lanes_iff (s : Spec) (x : Data) : flow s x ↔ (lanes s).yes x := by
  unfold flow language File.Path Grid.yes
  simp only [lanes]
  constructor
  · rintro ⟨a,c,h,w,p,g,v⟩
    refine ⟨⟨a,c,h,w⟩,p,?_,(cuts _ _ w).mp g⟩
    simp only [size_get]
    exact v
  rintro ⟨⟨a,c,h,w⟩,p,v,g⟩
  refine ⟨a,c,h,w,p,(cuts _ _ w).mpr g,?_⟩
  simp only [size_get] at v
  exact v

theorem lanes_visible (s : Spec) : Visible tape (lanes s) := by
  have h := parser.n.mul (num _ 2)
  refine ⟨is_code.and ((parser.full s).and ((parser.m.eq h).and (parser.word s))),
    parser.n,h,parser.cap,parser.bound,?_,?_⟩
  · intro T V p a i e
    exact (parser.size a e).fee s
  intro T V p a t i u e b
  have f := ((parser.endpt a false e).le u).and (u.lt (parser.endpt a true e))
  exact (test V (b=true)).ite (f.ite (parser.size a e) (num _ 0)) (num _ 0)

theorem flow_member (s : Spec) : LocalNP (flow s) :=
  member (lanes_visible s) (lanes_iff s)

end
end Twin.Poly

