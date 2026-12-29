import Twin.CapsuleComplete

namespace Twin.Capsule
open Finset Row

namespace CNF

abbrev Lit (v : ℕ) := Fin v × Bool
abbrev Row3 (v : ℕ) := Fin 3 → Lit v
abbrev Source (v : ℕ) := List (Row3 v)
variable {v : ℕ}

def holds (x : Bits v) (l : Lit v) := x l.1=l.2
def check (x : Bits v) (c : Row3 v) := ∃ j,holds x (c j)
def sat (G : Source v) (x : Bits v) := ∀ c∈G,check x c

def pair (l : Lit v) : Fin (2*v) :=
  ⟨2*l.1.val+(if l.2 then 0 else 1),by split <;> omega⟩

def edge (i : Fin v) : Triple (2*v) :=
  fun j => pair (i,decide (j=0))
def edges (v : ℕ) := List.ofFn (@edge v)

def double (G : Source v) : Formula (2*v) :=
  ⟨edges v,edges v ++ G.map (fun c => pair ∘ c)⟩

def fill (x : Bits v) : Bits (2*v) := fun i =>
  decide (x ⟨i.val/2,by omega⟩ = decide (i.val%2=0))

def project (y : Bits (2*v)) : Bits v := fun i => y (pair (i,true))

theorem fill_at (x : Bits v) (l : Lit v) :
    fill x (pair l)=true ↔ holds x l := by
  have e : (pair l).val/2=l.1.val := by
    simp only [pair]
    split <;> omega
  have g : decide ((pair l).val%2=0)=l.2 := by
    rcases l with ⟨i,c⟩
    cases c <;> simp [pair]
  unfold fill
  rw [decide_eq_true_eq,g,show (⟨(pair l).val/2,_⟩ : Fin v)=l.1 from Fin.ext e]
  rfl

theorem fill_both (x : Bits v) (b : Bool) (e) (a : e∈edges v) : hit b (fill x) e := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp a
  have q : fill x (pair (i,true))=true ↔ x i=true := fill_at x _
  have p : fill x (pair (i,false))=true ↔ x i=false := fill_at x _
  by_cases h : x i=b
  · exact ⟨0,show fill x (pair (i,true))=b by cases b <;> grind⟩
  exact ⟨1,show fill x (pair (i,false))=b by cases b <;> grind⟩

theorem reflect (x : Bits v) (c : Row3 v) : hit true (fill x) (pair ∘ c) ↔ check x c :=
  exists_congr fun j => fill_at x (c j)

theorem lift {G : Source v} {x : Bits v} (h : sat G x) : (double G).sat (fill x) := by
  refine ⟨fill_both x false,?_⟩
  intro e a
  rcases List.mem_append.mp a with b|b
  · exact fill_both _ _ _ b
  obtain ⟨c,d,rfl⟩ := List.mem_map.mp b
  exact (reflect x c).mpr (h _ d)

theorem project_at {G : Source v} {y : Bits (2*v)} (h : (double G).sat y)
    (l : Lit v) (b : y (pair l)=true) : holds (project y) l := by
  rcases l with ⟨i,g⟩
  cases g
  · obtain ⟨j,w⟩ := h.1 (edge i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    change y (pair (i,decide (j=0)))=false at w
    change y (pair (i,true))=false
    cases r : decide (j=0) <;> rw [r] at w
    · exact (Bool.false_ne_true (w.symm.trans b)).elim
    exact w
  exact b

theorem read {G : Source v} {y : Bits (2*v)} (h : (double G).sat y) :
    sat G (project y) := by
  intro c m
  obtain ⟨i,a⟩ := h.2 (pair ∘ c) (List.mem_append_right _ (List.mem_map.mpr ⟨c,m,rfl⟩))
  exact ⟨i,project_at h _ a⟩

theorem reduction (G : Source v) :
    (∃ x,sat G x) ↔ ∃ y,(double G).sat y :=
  ⟨fun ⟨_,h⟩ => ⟨_,lift h⟩,fun ⟨_,h⟩ => ⟨_,read h⟩⟩
end CNF

end Twin.Capsule

