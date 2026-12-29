import Twin.PacePort

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace Desk

structure Head where
  state : ℕ
  ip : ℕ
  port : Port
  deriving DecidableEq

structure Box where
  info : Head
  data : ℕ
  deriving DecidableEq

def header (x : Seed) (c : Config) : Head :=
  ⟨c.state,c.ip,x.port c.work⟩
def record (x : Seed) (c : Config) (i : ℕ) : Box :=
  ⟨header x c,x.word c.mem i⟩
def nextHead (x : Seed) (a : Head) (r : Rule) : Head :=
  ⟨r.new,TM.move a.ip r.scan,x.advance a.port r.walk⟩

theorem after (x : Seed) (c : Config) (r : Rule) :
    nextHead x (header x c) r=header x (c.perform r) := by
  simp only [nextHead,header,Seed.advance_port,Config.perform]

namespace Machine
variable (M : Machine) (x : Seed)

def startHead : Head := ⟨M.start,0,⟨0,1⟩⟩
theorem header_first : header x M.first=M.startHead := by
  simp [header,first,startHead,x.start]

def single (t : ℕ) (a : Box) :=
  a.info.ip≤x.data.length ∧ a.info.port.tile<x.K ∧
    (t=0 → a.info=M.startHead ∧ a.data=0) ∧
    (t=x.T → a.info.state∈M.accept)

def switch (a b : Box) (r : Rule) :=
  a.info.state=r.old ∧ x.symbol a.info.ip=r.input ∧
    a.data / a.info.port.key % 2=r.bit.toNat ∧
    b.info=nextHead x a.info r ∧
    b.data=Seed.replace a.info.port.key a.data r.write

def active (a b : Box) := b=a ∨ ∃ r∈M.rules, switch x a b r

def link (i : ℕ) (a b : Box) :=
  (i=a.info.port.tile → M.active x a b) ∧
    (i≠a.info.port.tile → b.data=a.data)

abbrev Panel (x : Seed) := Fin x.K → Box
def Checks (e : ℕ → Panel x) :=
  (∀ t, t≤x.T → ∀ i, M.single x t (e t i)) ∧
  (∀ t, t≤x.T → ∀ i j, (e t i).info=(e t j).info) ∧
  ∀ t, t<x.T → ∀ i : Fin x.K, M.link x i.val (e t i) (e (t+1) i)
def points (c : Config) (p : Panel x) := ∀ i, p i=record x c i.val

theorem identifies (t : ℕ) {a : Box} (v : M.single x t a) {c : Config}
    (e : a.info=header x c) : x.room c := by
  obtain ⟨u,b,_⟩ := v
  rw [e] at u b
  exact ⟨u,x.g_lt.mp b⟩

theorem quiet (a : Box) (i : ℕ) : M.link x i a a :=
  ⟨fun _ => Or.inl rfl,fun _ => rfl⟩

end Machine

end Desk

end
end Twin.Pace

