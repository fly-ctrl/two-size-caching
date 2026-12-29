import Twin.PaceMeet
import Twin.PolyCTimeClass

namespace Twin.Pace
open Finset Poly
noncomputable section

open Counter
variable {c : Cmd} {x : Data}

/-- One specified output symbol. No output buffer is part of the configuration. -/
structure Cell (c : Cmd) where
  label : PC c
  reg : Fin (registers c) → ℕ
  bit : Option Bool

def input (x : Data) : Counter.Input := ⟨x,fun _ => false⟩

def observe (i : ℕ) (s : PC c × Store) : Cell c :=
  ⟨s.1,fun j => s.2.reg j.val,s.2.out i⟩

def Cell.get (u : Cell c) (j : ℕ) :=
  if h : j<registers c then u.reg ⟨j,h⟩ else 0

def Cell.tick (i : ℕ) (x : Data) (u : Cell c) : Cell c :=
  let z : Store := ⟨u.get,fun _ => u.bit⟩
  observe i (Counter.advance (input x) (u.label,z))

def beginAt (c : Cmd) : Cell c := ⟨entry c,fun _ => 0,none⟩

def watch (c : Cmd) (x : Data) (i t : ℕ) :=
  (Cell.tick (c:=c) i x)^[t] (beginAt c)

theorem Act_clear (a : Act) {s : Store} {k : ℕ} (u : s.clear k) (e : a.last<k) :
    (a.tick s).clear k := by
  cases a with
  | skip | put => exact u
  | up i | down i =>
    change i<k at e
    intro j h
    simp only [Act.tick]
    rw [Store.other _ _ (show j≠i by omega)]
    exact u _ h

theorem get_eq (i : ℕ) (s : PC c × Store) (u : s.2.clear (registers c)) :
    (observe i s).get=s.2.reg := by
  funext j
  by_cases h : j<registers c
  · simp [Cell.get,h,observe]
  simp [Cell.get,h,u j (by omega)]

theorem same_test (a : Inst (PC c)) (s v : Store) (h : s.reg=v.reg) :
    a.dest (input x) s=a.dest (input x) v := by
  obtain ⟨f,g⟩ := s
  obtain ⟨k,l⟩ := v
  change f=k at h
  subst k
  unfold Inst.dest Inst.passed
  cases a.jump with
  | none => rfl
  | some t => cases t <;> rfl

theorem tick_eq (i : ℕ) (s : PC c × Store) (u : s.2.clear (registers c)) :
    Cell.tick i x (observe i s)=observe i (Counter.advance (input x) s) := by
  unfold Cell.tick
  simp only [get_eq i s u,Counter.advance]
  obtain ⟨q,⟨f,g⟩⟩ := s
  change observe i ((PC.inst q).dest _ ⟨f,fun _ => g i⟩,
      (PC.inst q).op.tick ⟨f,fun _ => g i⟩) = _
  simp only [observe]
  rw [same_test _ (Store.mk f (fun _ => g i)) (Store.mk f g) rfl]
  cases (PC.inst q).op <;> simp [Act.tick,Store.set,Store.put,Function.update_apply]

end
end Twin.Pace
