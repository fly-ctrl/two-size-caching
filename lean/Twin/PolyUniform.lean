import Twin.PolyRecover

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace Uniform
variable {r : ℕ} {L : Check D r} (u : Uniform R L)

theorem radix (u : Uniform R L) : Easy R L.radix := u.bound.succ
theorem scale (u : Uniform R L) : Easy R L.scale := u.radix.pow r
theorem nodes (u : Uniform R L) : Easy R L.nodes := (u.rows.mul u.scale).succ

variable {p : D' → D} {i j : D' → ℕ}
theorem row (u : Uniform R L) (a : View R S p) (e : Easy S i) :
    Easy S (fun x => L.row (p x) (i x)) := (e.sub (num _ 1)).div (a u.scale)

theorem color (u : Uniform R L) (a : View R S p) (e : Easy S i) :
    Easy S (fun x => L.color (p x) (i x)) :=
  e.zero.ite (num _ 0) (u.row a e).succ

theorem answer (u : Uniform R L) (a : View R S p) (e : Easy S i) (k : Fin r) :
    Easy S (fun x => L.answer (p x) (i x) k) :=
  (((e.sub (num _ 1)).mod (a u.scale)).div (a (u.radix.pow k.val))).mod (a u.radix)

theorem agrees (u : Uniform R L) (a : View R S p) (e : Easy S i) (h : Easy S j) :
    Fast S (fun x => L.agrees (p x) (i x) (j x)) := by
  unfold Check.agrees Check.link
  apply every
  intro k
  apply every
  intro z
  exact ((u.addr a (u.row a e) k).eq (u.addr a (u.row a h) z)).imp
    ((u.answer a e k).eq (u.answer a h z))

theorem valid (u : Uniform R L) (a : View R S p) (e : Easy S i) :
    Fast S (fun x => L.valid (p x) (i x)) := by
  exact e.zero.not.imp ((u.ok a (u.row a e)
    (a:=fun x => L.answer (p x) (i x)) (u.answer a e)).and (u.agrees a e e))

theorem graph (u : Uniform R L) : Matrix R (n:=L.nodes) L.graph := by
  refine ⟨u.nodes,?_⟩
  intro T V p a i j e h
  have b := (u.color a e).ne (u.color a h)
  have f := e.zero.not.imp (h.zero.not.imp (u.agrees a e h))
  apply (b.and ((u.valid a e).and ((u.valid a h).and f))).not.congr
  intro x
  rw [Check.graph,conflict_iff]
  simp only [Check.pair,ne_eq,Fin.ext_iff,Check.bucket]

end Uniform

theorem LocalNP.hard {A : Language} (a : LocalNP A) (s : Spec) (w : Want) :
    ManyOne A (w.language s) := by
  obtain ⟨r,L,u,g⟩ := a
  exact from_graph s u.graph u.rows.succ (fun _ => Nat.succ_pos _)
    (fun _ => Nat.succ_pos _) (fun x => (g x).trans (L.accepts_iff x)) w

end
end Twin.Poly

