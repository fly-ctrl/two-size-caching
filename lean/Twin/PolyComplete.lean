import Twin.PolyBill

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

def pages (s : Spec) (b : Bool) : Grid Data where
  legal x := (decode x).code=x ∧ (decode x).full s ∧ (decode x).W.Twice s
  width x := (decode x).n
  slots x := (decode x).m
  cap x := (decode x).C
  target x := 2*(decode x).fees s-(decode x).Z
  profit x i := s.fee ((decode x).size i)
  load x := (decode x).usage b

theorem pages_iff (s : Spec) (b : Bool) (x : Data) : caching s b x ↔ (pages s b).yes x := by
  unfold caching language File.Cache Grid.yes
  simp only [pages]
  constructor
  · rintro ⟨a,c,h,k⟩
    obtain ⟨L,w,u⟩ := Mirror.of_twice (F:=decode x) h
    exact ⟨⟨a,c,h⟩,(u.iff b).mp k⟩
  rintro ⟨⟨a,c,h⟩,k⟩
  obtain ⟨L,w,u⟩ := Mirror.of_twice (F:=decode x) h
  exact ⟨a,c,h,(u.iff b).mpr k⟩

theorem pages_visible (s : Spec) (b : Bool) : Visible tape (pages s b) :=
  ⟨is_code.and ((parser.full s).and (parser.typed s)),parser.n,parser.m,parser.cap,
   ((num _ 2).mul (parser.fees s)).sub parser.bound,
   fun {_ _ _} h {_} e => (parser.size h e).fee s,
   fun {_ _ _} h {_ _} t e => parser.usage b h t e⟩

theorem cache_member (s : Spec) (b : Bool) : LocalNP (caching s b) :=
  member (pages_visible s b) (pages_iff s b)

theorem complete (s : Spec) (w : Want) : Complete (w.language s) := by
  refine ⟨?_,fun _ a => a.hard s w⟩
  cases w with
  | path => exact flow_member _
  | cache b => exact cache_member _ _

theorem complete12 (u v : ℕ) (hu : 0<u) (hv : 0<v) (w : Want) :
    Complete (w.language (Reduction.oneTwo u v hu hv)) :=
  complete _ _

end
end Twin.Poly

