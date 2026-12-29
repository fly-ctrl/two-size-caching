import Twin.CapsulePlan
import Twin.Bundle

namespace Twin.Capsule
open Finset Row

namespace Copy
variable {n : ℕ} (B : Bundle n) (D V : Row n)
abbrev Ix := (Σ v : Fin n, Fin (B.num v))

def group : Board := ⟨B.net,fun i => decide (i.2.val=0)⟩
def get (i : Ix B) : Bool := decide (i.2.val < D i.1/(B.task i.1).d)
def location (i : Ix B) := pre V i.1.val + if get B D i then (B.task i.1).d*i.2.val else 0

structure Supply : Prop where
  size : ∀ v, 0<(B.task v).d
  exact_div : ∀ v, (B.task v).d ∣ D v
  high : ∀ v, D v ≤ (B.task v).d*B.num v
  low : ∀ v, (B.task v).d ≤ D v

variable {B D}
theorem Supply.available (h : Supply B D) (v : Fin n) :
    0 < D v/(B.task v).d ∧ D v/(B.task v).d ≤ B.num v := by
  refine ⟨Nat.div_pos (h.low v) (h.size v),?_⟩
  apply Nat.le_of_mul_le_mul_left _ (h.size v)
  rw [Nat.mul_div_cancel' (h.exact_div v)]
  exact h.high v

theorem Supply.selected (h : Supply B D) : B.row (get B D) = D := by
  funext v
  let c := D v/(B.task v).d
  have f : (univ.filter (fun j : Fin (B.num v) => get B D ⟨v,j⟩=true)).card=c := by
    rw [show univ.filter (fun j : Fin (B.num v) => get B D ⟨v,j⟩=true) =
      univ.map (Fin.castLEEmb (show c≤B.num v from (h.available v).2)) by
       apply Finset.ext
       intro z
       simp only [mem_filter,mem_univ,true_and,get,decide_eq_true_eq,mem_map]
       exact ⟨fun a => ⟨⟨z.val,a⟩,Fin.ext rfl⟩,fun ⟨j,e⟩ => by
         subst z; exact j.isLt⟩,card_map,card_univ,Fintype.card_fin]
  unfold Bundle.row Bundle.chosen
  change (B.task v).d * (univ.filter (fun j : Fin (B.num v) => get B D ⟨v,j⟩=true)).card=_
  rw [f,Nat.mul_div_cancel' (h.exact_div v)]

theorem Supply.respond (h : Supply B D) (i : Ix B) (e : get B D i=false) :
    (group B).lead i=false ∧ ∃ j, (group B).lead j=true ∧ get B D j=true ∧
    B.task j.1=B.task i.1 ∧ location B D V j=location B D V i := by
  have c := (h.available i.1).1
  have z : i.2.val≠0 := by simp only [get,decide_eq_false_iff_not] at e;omega
  let j : Ix B := ⟨i.1,⟨0,lt_of_le_of_lt (Nat.zero_le _) i.2.isLt⟩⟩
  refine ⟨decide_eq_false z,j,by simp [group,j],decide_eq_true c,rfl,?_⟩
  simp [location,e,j]

theorem Supply.range (h : Supply B D) (i : Ix B) :
    pre V i.1.val ≤ location B D V i ∧
    location B D V i + (B.task i.1).d ≤ pre V i.1.val+D i.1 := by
  unfold location
  refine ⟨Nat.le_add_right _ _,?_⟩
  rw [add_assoc]
  apply Nat.add_le_add_left
  split
  next y =>
    have c := of_decide_eq_true y
    have g := Nat.mul_le_mul_left (B.task i.1).d (Nat.succ_le_of_lt c)
    rw [Nat.mul_succ,Nat.mul_div_cancel' (h.exact_div i.1)] at g
    exact g
  exact (zero_add _).le.trans (h.low _)
end Copy

end Twin.Capsule
