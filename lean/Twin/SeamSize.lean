import Twin.SeamFrame

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

open Capsule.CNF

def items (s : Spec) (n T r c : ℕ) :=
  n+T*((3*(2*r)+4)*s.L)+T*s.h+
    (2*s.h*(3*(2*r)+4)+2*s.m*(2*(2*r)+3)+
      3*(2*r+2*c)*per s (2*r)+s.h)

namespace Kit
variable {s : Spec} (k : Kit s) {v : ℕ} (G : Source v)

def bound := items s k.n k.T (mass G+k.n) G.length

theorem bill : k.bound G=k.countLimit (k.size G) + (jobs s (k.formula G)+s.h) := by
  unfold bound countLimit jobs capacity formula Cols
  rw [Key.length,size,Key.size]
  rfl

theorem card :
    Fintype.card ((k.net (k.size G)).Id ⊕ (unitNet s (k.formula G)).Id) ≤ k.bound G := by
  rw [k.bill,Fintype.card_sum]
  exact Nat.add_le_add (k.core _ (k.enough G)).2 (count s _ (Key.frontier _) 0).le

theorem capacity_eq : k.cap G=(3*(2*(mass G+k.n))+4)*s.L := by
  rw [cap,size,Key.size,capacity]

def quadratic (s : Spec) (T : ℕ) :=
  let p := s.h*(s.m+s.h)+s.m+2*s.h
  1+10*T*s.L+T*s.h+20*s.h+14*s.m+168*p+s.h

theorem square : k.bound G ≤ quadratic s k.T*(mass G+k.n)^2 := by
  let r := mass G+k.n
  let p := s.h*(s.m+s.h)+s.m+2*s.h
  have h : 1≤r := by unfold r mass;omega
  have e : r≤r^2 := by rw [sq];exact Nat.le_mul_of_pos_right _ h
  have m : 1≤r^2 := h.trans e
  have j : k.n≤r^2 := (Nat.le_add_left ..).trans e
  have a : 3*(2*r)+4≤10*r := by omega
  have b : 2*(2*r)+3≤7*r := by omega
  have q : per s (2*r) ≤ 2*(7*r)*p := by
    unfold per
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b))
  have l : 3*(2*r+2*G.length)≤12*r := by unfold r mass;omega
  calc
    k.bound G ≤ r^2+k.T*((10*r^2)*s.L)+(k.T*s.h)*r^2+
      (2*s.h*(10*r^2)+2*s.m*(7*r^2)+12*r*(2*(7*r)*p)+s.h*r^2) := by
        unfold bound items
        exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add j
          (Nat.mul_le_mul_left k.T (Nat.mul_le_mul_right _ (by omega))))
          (Nat.le_mul_of_pos_right _ m))
          (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega)))
            (Nat.mul_le_mul l q)) (Nat.le_mul_of_pos_right _ m))
    _ = quadratic s k.T*r^2 := by unfold quadratic p;ring

end Kit

end
end Twin.Seam

