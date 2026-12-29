import Twin.RelayEncode

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {v : ℕ} (s : Spec) (g : Source v)

def exportPath : File :=
  let F := CNF.build g
  let A := circuit s F
  let V := (A.out 0).print s (Cols (2*mass g)+3)
  ⟨⟨sizes V,endpoints V⟩,capacity s (2*mass g),target s F⟩

def exportCache : File :=
  let F := CNF.build g
  let A := circuit s F
  let V := (A.out 0).print s (Cols (2*mass g)+3)
  ⟨⟨sizes V,requests V⟩,capacity s (2*mass g),budget s F⟩

def exportLP : List ℕ :=
  let F := CNF.build g
  let A := circuit s F
  (A.out 0).N.num.list (Mist.amounts s F)

theorem export_path : exportPath s g=pathFile s g := by
  let A := circuit s (CNF.build g)
  let V := (A.out 0).print s (Cols (2*mass g)+3)
  dsimp only [exportPath]
  rw [flow_eq V A.valid]
  rfl

theorem export_cache : exportCache s g=cacheFile s g := by
  let A := circuit s (CNF.build g)
  let V := (A.out 0).print s (Cols (2*mass g)+3)
  dsimp only [exportCache]
  rw [requests_eq V A.valid]
  rfl

theorem export_lp : exportLP s g=loadFile s g := by
  dsimp only [exportLP]
  rw [Number.list_eq]
  rfl

theorem export_correct :
    Response s (∃ a,CNF.sat g a) (exportPath s g).code (exportCache s g).code
      (pack (exportLP s g)) := by
  rw [export_lp,export_path,export_cache]
  exact result s g

end
end Twin.Relay

