import Twin.PaceTag

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace Desk

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Seed

def content (x : Seed) := List.ofFn (fun i : Fin x.data.length => x.symbol i.val)
def fields (x : Seed) := x.T::x.K::x.cap::x.content
def encode (x : Seed) := pack x.fields
abbrev env := byte encode

theorem parse : Flat env fields := decode_list (fun _ => rfl)
theorem clock : Easy env T := parse.atIndex (num _ 0)
theorem blocks : Easy env K := parse.atIndex (num _ 1)
theorem magnitude : Easy env cap := parse.atIndex (num _ 2)
theorem payload : Flat env content := parse.drop (num _ 3)
theorem len : Easy env (fun x => x.data.length) :=
  payload.len.congr fun _ => List.length_ofFn

theorem scan (x : Seed) (i : ℕ) : cell x.content i=x.symbol i := by
  by_cases h : i<x.data.length
  · exact cell_of (fun j : Fin x.data.length => x.symbol j.val) ⟨i,h⟩
  simp [cell,content,List.getD_eq_getElem?_getD,
    symbol,TM.initial,h]

theorem on_tape {p : D → Seed} (v : View env R p)
    {i : D → ℕ} (a : Easy R i) : Easy R (fun x => (p x).symbol (i x)) :=
  (payload.get v a).congr fun _ => scan _ _

theorem small (x : Seed) :
    x.encode.length≤x.T+x.K+x.cap+3+3*x.data.length := by
  have u : (pack x.content).length≤3*x.data.length := by
    rw [pack_len,span]
    calc
      _ ≤ ∑ _i : Fin x.content.length, 3 := by
        apply sum_le_sum
        intro i _
        rw [if_pos i.isLt,scan]
        simp only [symbol,TM.initial]
        split_ifs <;> decide
      _ = 3*x.data.length := by
        rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,content,List.length_ofFn]
        omega
  simp only [encode,fields,pack,block,List.length_append,List.length_replicate,
    List.length_cons]
  omega

theorem major (M : Machine) : Easy env (fun x => x.count M) :=
  len.succ.mul (blocks.mul (magnitude.mul (magnitude.mul (num _ M.limit))))
end Seed

end Desk

end
end Twin.Pace
