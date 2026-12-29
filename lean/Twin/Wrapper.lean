import Twin.SwapGain
import Twin.Restrict

/-!
An entry period forces columns 1 through k in zero-based indexing.
The cheap solution would need column 0. Genuine solutions use columns
k+1 through k+n. A marked test in a separate period permits a controlled loss.
-/
namespace Twin.Wrap
open Row Series

def slots (n k : ℕ) := k+1+n
abbrev Col (n k : ℕ) := Fin (slots n k)

def lower (n k : ℕ) : Col n k := ⟨0,by unfold slots; omega⟩
def upper (n k : ℕ) : Col n k := ⟨k,by unfold slots; omega⟩

def team (n k : ℕ) : Finset (Col n k) :=
  Finset.univ.filter (fun i => 0 < i.val ∧ i.val < k)
def entry (n k : ℕ) := insert (upper n k) (team n k)
def spare (n k : ℕ) := insert (lower n k) (team n k)

def shift (n k : ℕ) : Fin n ↪o Col n k where
  toFun i := ⟨k+1+i.val,by unfold slots; omega⟩
  inj' := by intro i j e; exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  map_rel_iff' := by
    intro i j
    change k+1+i.val ≤ k+1+j.val ↔ i.val ≤ j.val
    omega

variable {n k : ℕ}

@[simp] theorem entry_mem (hk : 0 < k) (i : Col n k) :
    i ∈ entry n k ↔ 0 < i.val ∧ i.val ≤ k := by
  simp [entry,team,upper,Fin.ext_iff]
  omega

@[simp] theorem spare_mem (hk : 0 < k) (i : Col n k) :
    i ∈ spare n k ↔ i.val < k := by
  simp [spare,team,lower,Fin.ext_iff]
  omega

theorem entry_card (n : ℕ) (hk : 0 < k) : (entry n k).card = k := by
  let f : Fin k ↪ Col n k :=
    ⟨fun i => ⟨i.val+1,by unfold slots; omega⟩,
      fun _ _ e => Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))⟩
  have e : entry n k = Finset.univ.map f := by
    ext i
    rw [entry_mem hk,Finset.mem_map]
    constructor
    · rintro ⟨l,h⟩
      exact ⟨⟨i.val-1,by omega⟩,Finset.mem_univ _,Fin.ext (show i.val-1+1=i.val by omega)⟩
    · rintro ⟨j,_,rfl⟩
      change 0 < j.val+1 ∧ j.val+1 ≤ k
      omega
  rw [e,Finset.card_map,Finset.card_fin]

theorem spare_card (n : ℕ) (hk : 0 < k) : (spare n k).card = k := by
  have a := entry_card n hk
  have u : upper n k ∉ team n k := by simp [team,upper]
  have l : lower n k ∉ team n k := by simp [team,lower]
  rw [entry,Finset.card_insert_of_notMem u] at a
  rw [spare,Finset.card_insert_of_notMem l,a]

def initGraph (n k : ℕ) : Graph (slots n k) :=
  fun i j => !(decide (i ∈ entry n k ∧ j ∈ entry n k))
def jointGraph (n k : ℕ) : Graph (slots n k) :=
  fun i j => decide (i.val = k ∧ j.val = k+1)
def body (G : Graph n) (k : ℕ) : Graph (slots n k) :=
  fun i j => !(decide ((i ∈ spare n k ∧ j ∈ spare n k) ∨
    ∃ a b, shift n k a = i ∧ shift n k b = j ∧ G a b = false))

def stages (F : ℕ → Graph n) (k : ℕ) : ℕ → Graph (slots n k)
  | 0 => initGraph n k
  | 1 => jointGraph n k
  | i+2 => body (F i) k

theorem initial (n k : ℕ) : (initGraph n k).Free (entry n k) := by
  intro i j _ e a b
  simp [initGraph,a,b] at e

theorem enter_joint (n : ℕ) (hk : 0 < k) : (jointGraph n k).Free (entry n k) := by
  intro i j _ e _ b
  have := (entry_mem hk j).mp b
  simp [jointGraph] at e
  omega

theorem exit_joint (n : ℕ) (hk : 0 < k) : (jointGraph n k).Free (spare n k) := by
  intro i j _ e a _
  have := (spare_mem hk i).mp a
  simp [jointGraph] at e
  omega

theorem use_spare (G : Graph n) (k : ℕ) : (body G k).Free (spare n k) := by
  intro i j _ e a b
  simp [body,a,b] at e

theorem restrict_body (G : Graph n) (hk : 0 < k) (i j : Fin n) :
    body G k (shift n k i) (shift n k j) = G i j := by
  have u (a : Fin n) : shift n k a ∉ spare n k := by
    rw [spare_mem hk]
    change ¬ k+1+a.val < k
    omega
  have all (a b : Fin n) : shift n k a = shift n k b ↔ a = b :=
    (shift n k).injective.eq_iff
  simp [body,u,all]

theorem real_free (G : Graph n) (hk : 0 < k) (S : Finset (Fin n)) :
    (body G k).Free (S.map (shift n k).toEmbedding) ↔ G.Free S := by
  have eq : restrictGraph (shift n k) (fun _ => body G k) 0 = G :=
    funext fun i => funext fun j => restrict_body G hk i j
  exact (free_map _ (fun _ => body G k) 0 S).trans (congrArg (fun H : Graph n => H.Free S) eq).to_iff

theorem real_below (s : Spec) (hk : 0 < k) (S : Finset (Fin n)) (c : S.card = k) :
    below (mark s (entry n k)) (mark s (S.map (shift n k).toEmbedding)) := by
  intro r
  by_cases a : k < r
  · have h : pre (mark s (entry n k)) r = k*s.L := by
      rw [mark_count]
      calc
        _ = ∑ _i ∈ entry n k, s.L := by
          apply Finset.sum_congr rfl
          intro i hi
          exact if_pos (lt_of_le_of_lt ((entry_mem hk i).mp hi).2 a)
        _ = _ := by rw [Finset.sum_const,entry_card _ hk,smul_eq_mul]
    rw [h]
    apply (pre_le _ _).trans
    rw [mark_sum,Finset.card_map,c]
  · have h : pre (mark s (S.map (shift n k).toEmbedding)) r = 0 := by
      rw [mark_count,Finset.sum_map]
      apply Finset.sum_eq_zero
      intro i _
      apply if_neg
      change ¬ k+1+i.val < r
      omega
    rw [h]
    exact Nat.zero_le _

end Twin.Wrap
