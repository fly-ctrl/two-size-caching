import Twin.PolyColumn

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

def trip (l : List ℕ) (z t : ℕ) := if t%3=0 then cell l (t/3) else z+t/3

theorem expand_trip (l : List ℕ) (z : ℕ) :
    Wire.triples l z = List.ofFn (fun i : Fin (3*l.length) => trip l z i.val) := by
  let f := l.get
  have h : l=List.ofFn f := (List.ofFn_get _).symm
  conv_lhs => rw [h,Wire.triples_ofFn]
  rw [Wire.blocks (n:=l.length) rfl]
  congr 1
  apply congrArg List.ofFn
  funext i
  have d := cell_get l i
  have y : 3*i.val%3=0 := by omega
  have e : 3*i.val/3=i.val := by omega
  have u : (3*i.val+1)%3≠0 := by omega
  have v : (3*i.val+2)%3≠0 := by omega
  have t : (3*i.val+1)/3=i.val := by omega
  have w : (3*i.val+2)/3=i.val := by omega
  simp only [trip,f,y,e,u,v,t,w,d,↓reduceIte]

theorem Flat.triples {l : D → List ℕ} {z : D → ℕ} (u : Flat R l) (v : Easy R z) :
    Flat R (fun x => Wire.triples (l x) (z x)) := by
  simp only [expand_trip]
  apply flat_of ((num _ 3).mul u.len)
  intro T V p h i e
  have d := e.div (num V 3)
  exact (e.mod (num V 3)).zero.ite (u.get h d) ((h v).add d)

structure Raw (R : D → Env) (W : D → Wire) : Prop where
  sizes : Flat R (fun x => (W x).sizes)
  trace : Flat R (fun x => (W x).trace)

variable {W : D → Wire}

theorem Raw.expand (u : Raw R W) (s : Spec) : Raw R (fun x => (W x).expand s) := by
  refine ⟨u.sizes.app ?_,u.trace.triples u.sizes.len⟩
  have g := flat_of (f:=fun _ _ => s.b) u.trace.len (fun {_ _ _} _ _ _ => num _ _)
  simpa only [List.ofFn_const] using g

end
end Twin.Poly

