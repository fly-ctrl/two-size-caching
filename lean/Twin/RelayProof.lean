import Twin.RelayRooms

namespace Twin.Relay
open Finset Poly Capsule Capsule.CNF
section

variable {r n v : ℕ} {color : Fin n → Fin r} {rel : Fin n → Fin n → Prop}
    {x : Capsule.Bits (slots r n)} {f : Fin r → Fin n}


noncomputable def assignment (f : Fin r → Fin n) : Capsule.Bits (slots r n) := by
  classical
  exact fun k => if e : k.val<n then decide (∃ i, f i=⟨k.val,e⟩)
    else let u : Fin (r*(n+1)) := ⟨k.val-n,by have := k.isLt; unfold slots at this;omega⟩
         decide (u.modNat.val ≤ (f u.divNat).val)

theorem node_read (j : Fin n) : assignment f (node r j)=true ↔ ∃ i,f i=j := by
  simp [assignment,node]
  exact decide_eq_true_iff

theorem flag_read (i : Fin r) (j : Fin (n+1)) :
    assignment f (flagAt i j)=true ↔ j.val≤(f i).val := by
  let u : Fin (r*(n+1)) := finProdFinEquiv (i,j)
  have a : u.divNat=i ∧ u.modNat=j := Prod.mk.inj (finProdFinEquiv.symm_apply_apply (i,j))
  have b : ¬(flagAt i j).val<n := by simp [flagAt];omega
  rw [assignment,dif_neg b]
  have m : (flagAt i j).val-n=u.val := by
    change n+i.val*(n+1)+j.val-n=j.val+(n+1)*i.val
    rw [Nat.mul_comm i.val];omega
  dsimp only
  rw [show (⟨(flagAt i j).val-n,_⟩ : Fin (r*(n+1)))=u from Fin.ext m,
    a.1,a.2,decide_eq_true_eq]

theorem Chosen.write (a : Chosen color rel f) : Valid color rel (assignment f) := by
  refine ⟨fun i => (flag_read ..).mpr (Nat.zero_le _),?_,?_,?_⟩
  · intro i
    apply Bool.eq_false_iff.mpr
    rw [Ne,flag_read,Fin.val_last]
    exact Nat.not_le_of_gt (f i).isLt
  · intro i j h
    rw [flag_read,Fin.val_castSucc] at h
    rcases h.eq_or_lt with e|e
    · right
      have m : f i=j := Fin.ext e.symm
      exact ⟨m ▸ a.1 i,(node_read _).mpr ⟨i,m⟩⟩
    exact .inl ((flag_read ..).mpr e)
  intro i j h g e
  obtain ⟨k,rfl⟩ := (node_read _).mp h
  obtain ⟨l,rfl⟩ := (node_read _).mp g
  exact a.2 k l fun w => e (congrArg _ w)

theorem criterion : (∃ x,CNF.sat (clauses color rel) x) ↔ ∃ f,Chosen color rel f :=
  ⟨fun ⟨_,h⟩ => (valid_iff.mp h).read,fun ⟨_,h⟩ => ⟨_,valid_iff.mpr h.write⟩⟩

noncomputable def rows {D : Type} {d} (L : Check D d) (x : D) :=
  clauses (L.bucket x) (L.pair x)

theorem from_check {D : Type} {d} (L : Check D d) (x : D) :
    L.accept x ↔ ∃ y,CNF.sat (rows L x) y :=
  ((L.accepts_iff x).trans (L.selector x)).trans criterion.symm

end
end Twin.Relay
