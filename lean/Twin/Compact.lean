import Twin.Chained
import Twin.Restrict

/-!
Keep exactly two columns per input vertex. When needed one may first add
isolated vertices to the source to supply enough columns for an LP witness.
-/
namespace Twin.Chain
open Series

variable {k v : ℕ} (C : Chain k v) (s : Spec) (r : ℕ)

def home (z : Fin v × Bool) :=
  position s r (C.level z.1) ((C.color z.1,parity (C.level z.1)),z.2) z.1

theorem home_inj : Function.Injective (C.home s r) := by
  have distinct (i j : Slot k) (x y : Fin v) (t u : ℕ)
      (h : position s r t i x = position s r u j y) : i = j ∧ x = y := by
    rcases lt_trichotomy ((slots k).code i) ((slots k).code j) with l|g|l
    · exact ((C.layout s r).separate t u i j x y l).ne h |>.elim
    · have eq := (slots k).unique g
      subst j
      have e := Nat.add_left_cancel (congrArg Fin.val h)
      change min r (bank t i.1.2) * width s v + side i.2 x =
        min r (bank u i.1.2) * width s v + side i.2 y at e
      rcases lt_trichotomy (min r (bank t i.1.2)) (min r (bank u i.1.2)) with a|a|a
      · exact ((Rank.radix a (width_lt s i.2 x)).ne e).elim
      · rw [a] at e
        exact ⟨rfl,side_inj _ (Nat.add_left_cancel e)⟩
      · exact ((Rank.radix a (width_lt s i.2 y)).ne e.symm).elim
    · exact ((C.layout s r).separate u t j i y x l).ne h.symm |>.elim
  rintro ⟨x,d⟩ ⟨y,b⟩ h
  unfold home at h
  obtain ⟨l,e⟩ := distinct _ _ _ _ _ _ h
  exact Prod.ext e (congrArg (fun i : Slot k => i.2) l)

def support := Finset.univ.image (C.home s r)

theorem count : (C.support s r).card = 2*v := by
  rw [support, Finset.card_image_of_injective _ (C.home_inj s r), Finset.card_univ,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm]

def embedding := (C.support s r).orderEmbOfFin (C.count s r)

def small := restrictGraph (C.embedding s r) (C.conflicts s r)

theorem covered (hk : 0 < k) (t : ℕ) (S : Finset (Fin (columns s k v r)))
    (card : S.card = 4*k) (ok : (C.conflicts s r t).Free S) :
    ∀ i ∈ S, i ∈ Set.range (C.embedding s r) := by
  rw [embedding,Finset.range_orderEmbOfFin]
  have many : 1 < Fintype.card (Slot k) := by rw [slot_count]; omega
  obtain ⟨f,a,rfl⟩ := Layout.recover (D:=C.layout s r) many
    (card.trans (slot_count _).symm) ok
  intro j hj
  obtain ⟨⟨i,d⟩,_,rfl⟩ := Finset.mem_image.mp hj
  let x := f (i,d)
  have elig : C.eligible t i x :=
    (pair a (i,d) (i,!d) (by cases d <;> simp)).1
  have bank_eq : parity (bank t i.2) = i.2 := by
    rcases two_banks t i.2 with e|e <;> rw [e] <;> simp
  have cell : (C.color x,parity (C.level x)) = i := by
    rw [elig.2,elig.1,bank_eq]
  have eq : C.home s r (x,d) = position s r t (i,d) x := by
    unfold home
    dsimp only
    rw [cell]
    apply Fin.ext
    simp only [position,offset,elig.1]
    have h : bank (bank t i.2) i.2 = bank t i.2 := by
      exact if_pos bank_eq.symm
    rw [h]
  exact Finset.mem_image.mpr ⟨(x,d),Finset.mem_univ _,eq⟩

theorem compact_iff (hk : 0 < k) (hr : 0 < r) :
    C.Clique r ↔ Has s (C.small s r) (4*k) r := by
  exact (C.reduction s hk hr).trans
    (restrict_iff _ _ _ _ _ (fun t _ => C.covered s r hk t))

end Twin.Chain
