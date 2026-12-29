import Twin.PolyVisible
import Twin.Bijection

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

def File.size (F : File) (i : ℕ) := cell F.W.sizes i
def File.sym (F : File) (i : ℕ) := cell F.W.trace i
def File.m (F : File) := F.W.trace.length
def File.fees (F : File) (s : Spec) := ∑ i : Fin F.n, s.fee (F.size i.val)

theorem size_get (F : File) (i : Fin F.n) : F.size i.val=F.line.size i := cell_get _ i

theorem mem_cell (k : ℕ) (l : List ℕ) : k ∈ l ↔ ∃ i : Fin l.length, cell l i.val=k := by
  rw [List.mem_iff_get]
  exact exists_congr fun i => by rw [cell_get]

theorem Flat.mem {l : D → List ℕ} (u : Flat R l) (k : ℕ) : Fast R (fun x => k ∈ l x) := by
  simp only [mem_cell]
  apply u.len.any
  intro T V p h i e
  exact (u.get h e).eq (num _ k)

theorem Easy.spec {i : D → ℕ} (u : Easy R i) (s : Spec) :
    Fast R (fun x => s.size (i x)) := (u.eq (num _ s.a)).or (u.eq (num _ s.b))

namespace Reader
variable {F : D → File} {p : D' → D} {i : D' → ℕ}
theorem n (a : Reader R F) : Easy R (fun x => (F x).n) := a.wire.sizes.len
theorem m (a : Reader R F) : Easy R (fun x => (F x).m) := a.wire.trace.len

theorem pull (a : Reader R F) (h : View R S p) : Reader S (fun x => F (p x)) :=
  ⟨⟨a.wire.sizes.pull h,a.wire.trace.pull h⟩,h a.cap,h a.bound⟩

theorem size (a : Reader R F) (h : View R S p) (e : Easy S i) :
    Easy S (fun x => (F (p x)).size (i x)) := a.wire.sizes.get h e

theorem sym (a : Reader R F) (h : View R S p) (e : Easy S i) :
    Easy S (fun x => (F (p x)).sym (i x)) := a.wire.trace.get h e

theorem fees (a : Reader R F) (s : Spec) :
    Easy R (fun x => (F x).fees s) := by
  unfold File.fees
  apply a.n.collect
  intro T V p h i e
  exact (a.size h e).fee s

theorem full (a : Reader R F) (s : Spec) : Fast R (fun x => (F x).full s) :=
  ((num _ s.b).le a.cap).and ((a.wire.sizes.mem s.a).and (a.wire.sizes.mem s.b))

theorem sizes (a : Reader R F) (s : Spec) :
    Fast R (fun x => ∀ i : Fin (F x).n, s.size ((F x).size i.val)) := by
  apply a.n.all
  intro T V p h i e
  exact (a.size h e).spec s

end Reader

end
end Twin.Poly

