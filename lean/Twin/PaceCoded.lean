import Twin.PaceReduce

namespace Twin.Pace
open Finset Poly
noncomputable section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

structure Coded where
  colors : ℕ
  length : ℕ
  order : ℕ
  chain : Chain colors order
  many : 0<colors
  long : 0<length

theorem decode_list {enc : D → Data} {f : D → List ℕ}
    (g : ∀ x, enc x=pack (f x)) : Flat (byte enc) f := by
  have h := (raw.pull (Counter.same_input (R:=byte enc) (p:=enc) (fun _ => rfl))).unpack
  have e : (fun x => unpack (id (enc x)))=f := funext fun x => by simp [g,unpack_pack]
  rwa [e] at h

namespace Coded

def label (x : Coded) (u : Fin (x.order*x.order)) :=
  let p := finProdFinEquiv.symm u
  if x.chain.edge p.1 p.2 then 1 else 0

def payload (x : Coded) :=
  List.ofFn x.chain.level ++ List.ofFn (fun i => (x.chain.color i).val) ++
    List.ofFn x.label

def head (x : Coded) := x.colors::x.length::x.order::x.payload
def encode (x : Coded) := pack x.head
abbrev env := byte encode

theorem coded : Flat env head := decode_list (fun _ => rfl)
theorem k : Easy env colors := coded.atIndex (num _ 0)
theorem r : Easy env length := coded.atIndex (num _ 1)
theorem n : Easy env order := coded.atIndex (num _ 2)
theorem content : Flat env payload := coded.drop (num _ 3)

theorem data : Source env chain := by
  refine ⟨k,?_,?_,n,?_⟩
  · intro T V p h i e
    exact (content.get h e).congr fun x => by
      rw [payload,cell_app,if_pos (by simp;omega),cell_app,if_pos (by simp),cell_of]
  · intro T V p h i e
    exact (content.get h ((h n).add e)).congr fun x => by
      rw [payload,cell_app,if_pos (by simp),cell_app,if_neg (by simp)]
      simp only [List.length_ofFn,Nat.add_sub_cancel_left,cell_of]
  intro T V p h i j a b
  exact ((content.get h (((h n).add (h n)).add (b.add ((h n).mul a)))).eq
    (num _ 1)).congr fun x => by
      rw [payload,cell_app,if_neg (by simp)]
      simp only [List.length_append,List.length_ofFn,Nat.add_sub_cancel_left]
      have y := cell_of (p x).label (finProdFinEquiv (i x,j x))
      rw [finProdFinEquiv_apply_val] at y
      rw [y,label,Equiv.symm_apply_apply]
      simp

theorem file (s : Spec) (w : Want) :
    Translates encode (fun x => x.chain.Clique x.length) s w
      (fun x => 4*x.colors*s.L+extra s w) :=
  data.reduce s w r many long

end Coded

end
end Twin.Pace
