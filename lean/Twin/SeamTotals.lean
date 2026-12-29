import Twin.SeamTier

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {N : Net} {s : Spec} {T C : ℕ} {p q : N.Pick}
variable {i j d e W n : ℕ} {x y : Fin T → ℕ}
variable {t U V D B l m h : ℕ}

structure Widths (s : Spec) (n U V W : ℕ) : Prop where
  fill : s.a*U+s.b*V=W
  left : n+2*s.m≤U
  right : n+2*s.h≤V
  align : s.L∣W

theorem Widths.low (a : Widths s n U V W) : 2*s.L≤s.a*U ∧ 2*s.L≤W := by
  have e := a.fill
  have g := Nat.mul_le_mul_left s.a (show 2*s.m≤U by have := a.left;omega)
  rw [mul_left_comm s.a,s.a_mul_m] at g
  omega

theorem Widths.multiple (a : Widths s n U V W) : s.L∣volume s W n :=
  dvd_add (dvd_add a.align (dvd_mul_left ..)) (dvd_mul_left ..)

theorem Widths.height (a : Widths s n U V W) : 2*s.L≤volume s W n :=
  (a.low.2.trans (by unfold volume;omega))

def left (n : ℕ) := n+2
def right (n k : ℕ) := k-2*n-left n-1

theorem lengths (s : Spec) (n k) (e : 4*n+5≤k) :
    let W := (left n+right n k)*s.L
    Widths s n (left n*s.m) (right n k*s.h) W ∧ volume s W n + s.L = k*s.L := by
  let u := n+2
  let v := k-2*n-u-1
  have b : n+2≤v := by unfold v u;omega
  have f : u+v+n+n+1=k := by unfold v u;omega
  refine ⟨⟨?_,?_,?_,dvd_mul_left ..⟩,?_⟩
  · rw [mul_left_comm s.a,mul_left_comm s.b,s.a_mul_m,s.b_mul_h,add_mul (left n) (right n k)]
  · unfold left
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ s.m_pos) _
  · apply le_trans _ (Nat.mul_le_mul_right _ b)
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ s.h_pos) _
  change volume s ((u+v)*s.L) n + s.L = k*s.L
  rw [← f]
  unfold volume
  ring

theorem dimensions (s : Spec) (n k) (e : 4*n+5≤k) :
    ∃ U V W,Widths s n U V W ∧ volume s W n + s.L = k*s.L :=
  ⟨_,_,_,lengths s n k e⟩

def tickets (N : Net) (p : N.Pick) (T d m U : ℕ) : Fin T → ℕ :=
  fun t => U+(gaps N p t.val d m).card

theorem tickets_blue (N : Net) (p q : N.Pick) (t : Fin T)
    (d : ℕ) (g : 0<m) (l : N.count+2*m≤U) :
    ∃ V,2*m≤V ∧ tickets N p T d m U t=V+(gaps N q t.val d m).card := by
  have := occupied N p t.val d m g
  have := occupied N q t.val d m g
  have := busy_le N p t.val d
  unfold tickets
  exact ⟨U+(gaps N p t.val d m).card-(gaps N q t.val d m).card,by omega,by omega⟩

theorem ledger (a : Gap.Pair.Straight N s T) (p : N.Pick)
    (w : Widths s N.count U V W) (t : Fin T) :
    N.level p t.val+
      (s.a*tickets N p T s.a s.m U t+s.b*tickets N p T s.b s.h V t) =
    volume s W N.count := by
  unfold tickets volume
  rw [mul_add,mul_add]
  have := vacant_space a p t.val
  have := w.fill
  omega

end
end Twin.Seam
