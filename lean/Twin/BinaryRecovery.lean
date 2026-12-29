import Twin.BinaryFields

namespace Twin.Binary
open Finset Poly
section

variable {s : Spec} {F : File} {t : ℕ} {m : Option Bool} {b : Bool}

theorem restore {l : List ℕ} (a : target s m b F)
    (e : restrict (limit s l.length) l=entries F) :
    ∃ G,l=entries G ∧ target s m b G := by
  have u : total F=l.length := by
    rw [total,← e,restrict,List.length_map]
  have bounds := file_size F
  cases l with
  | nil => simp [entries,restrict] at e
  | cons C l =>
    cases l with
    | nil => simp [entries,restrict] at e
    | cons Z l =>
      have p := List.cons.inj e
      have q := List.cons.inj p.2
      have r := original (legal (target_good a) (adequate s u.le)) q.2
      let G : File := ⟨F.W,C,Z⟩
      refine ⟨G,congrArg (fun z => C::Z::z) r,?_⟩
      have y : lowerFile G (limit s (C::Z::l).length)=F := by
        exact congrArg₂ (File.mk F.W) p.1 q.1
      have hn : G.n=F.n := rfl
      have hm : G.m=F.m := rfl
      apply (preserves (F:=G) (adequate s (m:=(C::Z::l).length) (by omega))
        (adequate s (by omega))).mp
      rwa [y]

def reduce (s : Spec) (l : List ℕ) := pack (restrict (limit s l.length) l)

theorem reduced (s : Spec) (m : Option Bool) (b : Bool) (l : List ℕ) :
    language (target s m b) (reduce s l) ↔ language (target s m b) (pack l) := by
  rw [reduce,recode,recode]
  constructor
  · rintro ⟨F,h,g⟩
    exact restore g h
  rintro ⟨F,rfl,g⟩
  exact ⟨_,shortened g⟩

end
end Twin.Binary
