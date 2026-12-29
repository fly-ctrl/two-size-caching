import Twin.PaceBinary

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace Desk

structure Port where
  tile : ℕ
  key : ℕ
  deriving DecidableEq

namespace Seed
variable (x : Seed)
def port (p : ℕ) : Port := ⟨x.group p,x.mask p⟩
def right (a : Port) : Port :=
  if 2*a.key=x.cap then ⟨a.tile+1,1⟩ else ⟨a.tile,2*a.key⟩
def leftward (a : Port) : Port :=
  if a.key=1 then if a.tile=0 then a else ⟨a.tile-1,x.cap/2⟩
  else ⟨a.tile,a.key/2⟩
def advance (a : Port) (d : ℕ) : Port :=
  if d=0 then a else if d=1 then x.leftward a else x.right a

theorem start : x.port 0=⟨0,1⟩ := by simp [port,group,mask]
theorem loc {j : ℕ} (a : j<x.h) (i : ℕ) :
    x.port (addr x.h i j)=⟨i,2^j⟩ := by
  simp only [port,group,mask,div_addr a,mod_addr a]

theorem right_port (p : ℕ) : x.right (x.port p)=x.port (p+1) := by
  let i := p/x.h
  let j := p%x.h
  have h : j<x.h := Nat.mod_lt _ x.wide
  have z : p=addr x.h i j := (recover _ _).symm
  rw [z,x.loc h]
  by_cases a : j+1=x.h
  · have k : addr x.h i j + 1=addr x.h (i+1) 0 := by
      unfold addr
      rw [Nat.mul_succ]
      omega
    have m : 2 * 2^j=x.cap := by rw [←pow_succ',a,cap]
    rw [k,x.loc x.wide]
    simp [right,m]
  have k : addr x.h i j + 1=addr x.h i (j+1) := by unfold addr;omega
  have m : 2 * 2^j≠x.cap := (show 2 * 2^j<x.cap by
    rw [←pow_succ']
    exact Nat.pow_lt_pow_right (by decide) (by omega)).ne
  rw [k,x.loc (show j+1<x.h by omega)]
  simp [right,m,pow_succ']

theorem positive (p : ℕ) : 0 < (x.port p).key := Nat.two_pow_pos _

theorem left_right (a : Port) (_p : 0<a.key) : x.leftward (x.right a)=a := by
  unfold right
  split
  next h => simp [leftward,←h]
  next _ => simp [leftward,show 2*a.key≠1 by omega]

theorem left_port (p : ℕ) : x.leftward (x.port p)=x.port (p-1) := by
  cases p with
  | zero => simp [x.start,leftward]
  | succ i =>
    rw [←x.right_port]
    exact x.left_right _ (x.positive _)

theorem advance_port (p d : ℕ) :
    x.advance (x.port p) d=x.port (TM.move p d) := by
  simp only [advance,TM.move,left_port,right_port]
  split_ifs <;> rfl
end Seed

end Desk

end
end Twin.Pace
