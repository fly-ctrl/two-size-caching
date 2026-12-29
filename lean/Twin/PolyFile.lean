import Twin.PolyOutput

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

structure File where
  W : Wire
  C : ℕ
  Z : ℕ

def File.n (F : File) := F.W.sizes.length
def File.code (F : File) := pack (F.C :: F.Z :: F.n :: (F.W.sizes ++ F.W.trace))
def decode (x : Data) : File :=
  let a := unpack x
  let n := cell a 2
  let b := a.drop 3
  ⟨⟨b.take n,b.drop n⟩,cell a 0,cell a 1⟩

theorem decode_code (F : File) : decode F.code=F := by
  unfold decode File.code
  rw [unpack_pack]
  change File.mk ⟨(F.W.sizes++F.W.trace).take F.W.sizes.length,
    (F.W.sizes++F.W.trace).drop F.W.sizes.length⟩ F.C F.Z=F
  rw [List.take_left,List.drop_left]

def File.full (F : File) (s : Spec) :=
  s.b≤F.C ∧ s.a ∈ F.W.sizes ∧ s.b ∈ F.W.sizes

def File.line (F : File) : Line (Fin F.n) where
  size i := F.W.sizes.get i
  atTime e := cell F.W.trace (if e.2 then F.n+e.1.val else e.1.val)

def File.Path (F : File) (s : Spec) := F.full s ∧ F.W.trace.length=F.n*2 ∧
  F.line.Word s ∧ F.line.PathYes s F.C F.Z

def File.Cache (F : File) (s : Spec) (b : Bool) :=
  F.full s ∧ F.W.Twice s ∧ F.W.CacheYes s b F.C F.Z

def language (a : File → Prop) : Language := fun x => (decode x).code=x ∧ a (decode x)

theorem language_code (a : File → Prop) (F : File) : language a F.code ↔ a F := by
  simp only [language,decode_code,true_and]

def caching (s : Spec) (b : Bool) := language (fun F => F.Cache s b)
def flow (s : Spec) := language (fun F => F.Path s)

variable {a : D → List ℕ} {k : D → ℕ}
theorem Flat.drop (u : Flat R a) (h : Easy R k) :
    Flat R (fun x => (a x).drop (k x)) := by
  refine ⟨(u.len.sub h).congr fun _ => List.length_drop.symm,?_⟩
  intro T V p b i e
  exact (u.get b ((b h).add e)).congr fun _ => by
    simp only [cell,List.getD_eq_getElem?_getD,List.getElem?_drop]

theorem Flat.take (u : Flat R a) (h : Easy R k) :
    Flat R (fun x => (a x).take (k x)) := by
  refine ⟨((h.le u.len).ite h u.len).congr fun _ => ?_,?_⟩
  · rw [List.length_take,min_def]
  intro T V p b i e
  exact ((e.lt (b h)).ite (u.get b e) (num _ 0)).congr fun _ => by
    simp only [cell,List.getD_eq_getElem?_getD,List.getElem?_take]
    split <;> rfl

def Reader (R : D → Env) (F : D → File) : Prop :=
  Raw R (fun x => (F x).W) ∧ Easy R (fun x => (F x).C) ∧ Easy R (fun x => (F x).Z)

variable {F : D → File}
theorem Reader.wire (a : Reader R F) : Raw R (fun x => (F x).W) := a.1
theorem Reader.cap (a : Reader R F) : Easy R (fun x => (F x).C) := a.2.1
theorem Reader.bound (a : Reader R F) : Easy R (fun x => (F x).Z) := a.2.2

theorem Reader.code (a : Reader R F) : Bits R (fun x => (F x).code) :=
  (a.cap.cons (a.bound.cons
    (a.wire.sizes.len.cons (a.wire.sizes.app a.wire.trace)))).pack

theorem parser : Reader tape decode := by
  have u := raw.unpack
  have c := u.drop (num _ 3)
  have d := u.atIndex (num _ 2)
  exact ⟨⟨c.take d,c.drop d⟩,u.atIndex (num _ 0),u.atIndex (num _ 1)⟩

theorem is_code : Fast tape (fun x => (decode x).code=x) := parser.code.equal raw

end
end Twin.Poly
