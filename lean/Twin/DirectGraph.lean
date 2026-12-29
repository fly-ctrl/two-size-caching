import Twin.DirectComplete

namespace Twin.Direct
open Finset

namespace Layout
open Clock
variable {n : ℕ} (G : Graph n) (k : ℕ)

theorem result (S : Finset (Fin n)) :
    yieldOf (keep G k S) = n*(k+1)+S.card := by
  have y : yieldOf (keep G k S) = (∑ i, if keep G k S i=true then 1 else 0 : ℕ) := by
    simp [yieldOf]
  rw [y,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have per (i : Fin n) :
      (∑ j : Slot k, if keep G k S (.inl (i,j))=true then 1 else 0 : ℕ) =
        k+1+if i∈S then 1 else 0 := by
    by_cases x : i∈S
    · simp [keep,x,Slot]
    · have r : univ.filter (fun j : Slot k => j≠head k) =
          (univ : Finset (Slot k)).erase (head k) := by ext; simp
      simp only [keep,decide_eq_true_eq,x,false_or,sum_boole,r,Nat.cast_id,
        card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      simp
  simp only [per,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,sum_boole]
  simp [keep,Nat.mul_add]

theorem selection (t : ℕ) :
    (∃ p d, check (c:=k+2) (trace G k).line p d ∧ n*(k+1)+t≤yieldOf p)
      ↔ G.Independent t := by
  constructor
  · rintro ⟨p,d,q,r⟩
    have b := bound q
    obtain ⟨W,e,v⟩ := exists_subset_card_eq (show t≤(marked G k p).card by omega)
    exact ⟨W,v,fun i j u l h a => free q i j u l (e h) (e a)⟩
  rintro ⟨W,a,r⟩
  exact ⟨keep G k W,color G k W,legal G k W r,by rw [result,a]⟩

theorem decision (t : ℕ) (h : t≤n) :
    let T := trace G k
    let f := (T.page.order).input
    f.Twice unit ∧ (∀ i,f.size i=1) ∧
    f.len=2*(n*(k+2)+2*G.edges.card) ∧
    (f.Static unit true (k+2) (f.len-(n*(k+1)+t)) ↔ G.Independent t) := by
  let a := (trace G k).page
  have jobs := cards G k
  have u : a.order.input.len=2*Fintype.card (Id G k) := Nat.mul_comm _ _
  refine ⟨a.order.input_twice,a.size,u.trans (by rw [jobs]),?_⟩
  change a.order.input.Static unit true (k+2) (a.order.input.len-_) ↔ _
  rw [u,a.static,selection]
  rw [jobs,Nat.mul_add n k,Nat.mul_add n k]
  omega

end Layout

end Twin.Direct
