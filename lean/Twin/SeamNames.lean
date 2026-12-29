import Twin.SeamHousing

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

namespace Key
open Capsule.CNF
variable {v : ℕ} (G : Source v)

def base : Fin (mass G) := ⟨0,by unfold mass;omega⟩

def reverseName := Equiv.swap (flag G) (base G)
def rename (l : Lit (mass G)) : Lit (mass G) := (reverseName G l.1,l.2)
def source : Source (mass G) := (rest G).map fun c => rename G ∘ c
def homogeneous := double (source G)

theorem relabel (y : Bits (mass G)) : sat (source G) y ↔ sat (rest G) (y ∘ reverseName G) := by
  simp only [source,sat,List.forall_mem_map]
  rfl

theorem switch (y : Bits (mass G)) :
    sat (key G) (y ∘ reverseName G) ↔ y (base G)=false ∧ sat (source G) y := by
  rw [key_iff,relabel,rest_iff]
  simp only [Function.comp_apply,reverseName,Equiv.swap_apply_left]

theorem frontier : begins (homogeneous G) := by
  suffices h : ∀ m : ℕ,0<m → ∃ e es,edges m=e::es ∧ (e 0).val=0 from
    h (mass G) (by unfold mass;omega)
  intro m hm
  cases m with
  | zero => omega
  | succ m =>
    rw [edges,List.ofFn_succ]
    exact ⟨_,_,rfl,rfl⟩

theorem zero (i : Fin (2*mass G)) (h : i.val=0) :
    i=pair (base G,true) := Fin.ext h

theorem easy : ∃ x,(homogeneous G).sat x := by
  have p := (relabel G (fun _ => true)).mpr (ok_rest G)
  exact ⟨_,lift p⟩

theorem reduction :
    (∃ x,sat G x) ↔ ∃ y,(homogeneous G).sat y ∧ off y := by
  constructor
  · rintro ⟨x,h⟩
    let y := raiseBit G x ∘ (reverseName G).symm
    have e : y ∘ reverseName G=raiseBit G x := by
      funext i
      simp [y]
    obtain ⟨b,p⟩ := (switch G y).mp (e.symm ▸ turned G h)
    refine ⟨_,lift p,?_⟩
    intro i g
    rw [zero G i g]
    apply Bool.eq_false_iff.mpr
    rw [Ne,fill_at]
    exact fun r => Bool.false_ne_true (b.symm.trans r)
  rintro ⟨y,h,m⟩
  have b : project y (base G)=false := m _ rfl
  have p := (switch G (project y)).mpr ⟨b,read h⟩
  exact ⟨_,strip G p⟩
end Key

end
end Twin.Seam
