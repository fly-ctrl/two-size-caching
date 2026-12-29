import Twin.MistSample

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

variable {N : Net} {s : Spec} {w T C : ℕ} {x y z : Vector N}
    (a : N.Good s w 0 T) (b : (N.splitLine w).LP C y)
    (c : (N.splitLine w).LP C z) (m : ∀ i,y i + z i=x i+x i)

include a b c m in
theorem shared {t r} (p : N.amount x t r=C) : N.amount y t r=C := by
  have u := Net.amount_mid (N:=N) m t r
  have h := (a.lp.mp b).2 t r
  have k := (a.lp.mp c).2 t r
  linarith

theorem sub_in (y x : Vector N) (t r) :
    incoming N (y-x) t r=incoming N y t r-incoming N x t r := by
  rw [incoming,incoming,incoming,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem sub_out (y x : Vector N) (t r) :
    outgoing N (y-x) t r=outgoing N y t r-outgoing N x t r := by
  rw [outgoing,outgoing,outgoing,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp

include a b c m in
theorem direction (d : Saturated N x C 0 T) : Delta N x (y-x) 0 T := by
  constructor
  · intro i g
    obtain ⟨l,u⟩ := b.1 i
    obtain ⟨l',u'⟩ := c.1 i
    have e : (N.splitLine w).size i=(N.job i).d := rfl
    rw [e] at u u'
    have q := m i
    rw [Pi.sub_apply]
    rcases g with g|g <;> linarith
  intro t t0 t1 r p
  have dx := d.daily (t-1) (by omega) (by omega)
  have dy : N.across y (t-1)=C := by
    rw [← a.last_amount]
    exact shared a b c m (by rw [a.last_amount,dx])
  have e := ledger_eq a x t0 r
  have f := ledger_eq a y t0 r
  have g := shared a b c m (show N.amount x t r=C by linarith)
  rw [sub_in,sub_out]
  linarith

end
end Twin.Mist

