import Twin.BinaryContents

namespace Twin.Binary
open Finset Poly
section

variable {s : Spec} {F : File} {t : ℕ} {m : Option Bool} {b : Bool}

theorem unchanged {l : List ℕ} (e : ∀ i∈l,i<t) : restrict t l = l := by
  induction l with
  | nil => rfl
  | cons a l h =>
    exact congrArg₂ List.cons (min_eq_right (e a (.head _)).le)
      (h (fun i g => e i (.tail _ g)))

theorem original {l v : List ℕ} (e : ∀ i∈v,i<t) (h : restrict t l=v) : l=v := by
  subst v
  apply Eq.symm
  apply unchanged
  intro i g
  have a := e _ (List.mem_map_of_mem (f:=min t) g)
  omega

theorem recode (l : List ℕ) (a : File → Prop) :
    language a (pack l) ↔ ∃ F, l=entries F ∧ a F := by
  constructor
  · rintro ⟨h,g⟩
    exact ⟨_,(show entries (decode (pack l))=l by
      have u := congrArg unpack (show pack (entries (decode (pack l)))=pack l from h)
      rwa [unpack_pack,unpack_pack] at u).symm,g⟩
  rintro ⟨F,rfl,g⟩
  exact (language_code a F).mpr g

theorem shortened (a : target s m b F) :
    restrict (limit s (total F)) (entries F) = entries (lowerFile F (limit s (total F))) ∧
      target s m b (lowerFile F (limit s (total F))) := by
  have g := file_size F
  exact ⟨congrArg (fun z => (min (limit s (total F)) F.C)::(min (limit s (total F)) F.Z)::z)
    (unchanged (legal (target_good a) (adequate s le_rfl))),
    (preserves (adequate s (by omega)) (adequate s (by omega))).mpr a⟩

end
end Twin.Binary
