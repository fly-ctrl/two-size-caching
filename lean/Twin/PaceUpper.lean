import Twin.PaceUniform

namespace Twin.Pace
open Finset Poly
noncomputable section

def P (x : Data) := (decode x).busy
def Q (x : Data) := (decode x).held

theorem path_observe (s : Spec) : Observe tape (lanes s) P := by
  refine ⟨lanes_visible _,?_⟩
  intro T V p h t i b e
  exact ((parser.endpt h false e).le b).and (b.lt (parser.endpt h true e))

theorem cache_observe (s : Spec) (b : Bool) : Observe tape (pages s b) Q :=
  ⟨pages_visible _ _,fun {_ _ _} h {_ _} t e => parser.held h t e⟩

theorem path_geo (s : Spec) (x : Data) (v : (lanes s).legal x) :
    Nonempty (survey (lanes s) P x).Geometry := by
  obtain ⟨m,u⟩ := (clean_iff _ s).mp v.2.2.2
  let F := decode x
  refine ⟨fun j => F.endpt false j.val,fun j => F.endpt true j.val,
    fun j => (m.1 j).1,fun j => (m.1 j).2.le,fun _ _ => Iff.rfl,
    fun _ _ => Nat.zero_le _,?_,?_⟩
  · intro t j h
    change ¬F.busy t j.val at h
    change F.use t j.val false=F.use t j.val true
    simp [File.use,h]
  intro t j e
  change F.busy t j.val at e
  change 0<F.use t j.val true
  simp only [File.use,↓reduceIte,e]
  exact s.pos (u j)

theorem cache_geo (s : Spec) (b : Bool) (x : Data) (v : (pages s b).legal x) :
    Nonempty (survey (pages s b) Q x).Geometry := by
  let F := decode x
  obtain ⟨L,w,u⟩ := Mirror.of_twice (F:=F) (s:=s) v.2.2
  refine ⟨L.l,L.r,w.order,fun j => ((w.bound (j,true)).trans_eq u.len).le,u.live,?_,?_,?_⟩
  · intro t j
    change F.usage b _ _ _≤F.usage b _ _ _
    unfold File.usage
    split_ifs <;> first | exact Nat.zero_le _ | exact le_rfl | simp_all
  · intro t j h
    change ¬F.held t j.val at h
    change F.usage _ _ _ _=F.usage _ _ _ _
    simp [File.usage,h]
  intro t j e
  change F.held t j.val at e
  change 0<F.usage b _ _ _
  simp only [File.usage,e,and_self,or_true,↓reduceIte]
  rw [u.size j]
  exact s.pos (w.sizes _)

theorem upper (s : Spec) (w : Want) :
    Layers (fun x => (decode x).C+1) (w.language s) := by
  cases w with
  | path => exact (path_observe s).layers (path_geo s) (lanes_iff s)
  | cache b => exact (cache_observe s b).layers (cache_geo s b) (pages_iff s b)

theorem completeness (s : Spec) (w : Want) :
    Layers (fun x => (decode x).C+1) (w.language s) ∧
    ∀ K B, Layers K B → Translates id B s w (fun x => 4*K x*s.L+extra s w) :=
  ⟨upper s w,fun _ _ h => lower h s w⟩

end
end Twin.Pace
