import Twin.Ranks

namespace Twin.RankPath

variable {n k r : ℕ} (F : ℕ → Graph n)

def isolated (t : ℕ) : Graph (n+1) := fun i j =>
  if h : i.val < n ∧ j.val < n then F t ⟨i.val,h.1⟩ ⟨j.val,h.2⟩ else false

theorem on_old (t : ℕ) (i j : Fin n) :
    isolated F t i.castSucc j.castSucc = F t i j :=
  dif_pos ⟨i.isLt,j.isLt⟩

theorem on_new (t : ℕ) (i : Fin (n+1)) :
    isolated F t i (Fin.last n) = false :=
  dif_neg (by simp)

def push (A : Fin k ↪o Fin n) : Fin (k+1) ↪o Fin (n+1) := by
  let v : Fin (k+1) → Fin (n+1) := Fin.lastCases (Fin.last n) (fun i => (A i).castSucc)
  apply OrderEmbedding.ofStrictMono v
  intro i j h
  induction i using Fin.lastCases with
  | last => exact (h.not_ge (Fin.le_last j)).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp only [v,Fin.lastCases_castSucc,Fin.lastCases_last]
      exact Fin.castSucc_lt_last _
    | cast j =>
      simp only [v,Fin.lastCases_castSucc]
      exact Fin.castSucc_lt_castSucc_iff.mpr (A.strictMono (Fin.castSucc_lt_castSucc_iff.mp h))

@[simp] theorem push_old (A : Fin k ↪o Fin n) (i : Fin k) :
    push A i.castSucc = (A i).castSucc :=
  by simp [push,OrderEmbedding.ofStrictMono]

@[simp] theorem push_new (A : Fin k ↪o Fin n) : push A (Fin.last k) = Fin.last n :=
  by simp [push,OrderEmbedding.ofStrictMono]

def drop (A : Fin (k+1) ↪o Fin (n+1)) : Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i => ⟨(A i.castSucc).val,by
    have h := A.strictMono (Fin.castSucc_lt_last i)
    have := Fin.le_last (A (Fin.last k))
    exact h.trans_le this⟩) (fun _ _ h => A.strictMono (Fin.castSucc_lt_castSucc_iff.mpr h))

@[simp] theorem drop_eq (A : Fin (k+1) ↪o Fin (n+1)) (i : Fin k) :
    (drop A i).castSucc = A i.castSucc := rfl

theorem add_one : Steps F k r ↔ Steps (isolated F) (k+1) r := by
  constructor
  · rintro ⟨A,f,m⟩
    refine ⟨fun t => push (A t),?_,?_⟩
    · intro t a i j h
      induction j using Fin.lastCases with
      | last => rw [push_new,on_new]
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact (h.not_ge (Fin.le_last _)).elim
        | cast i =>
          rw [push_old,push_old,on_old]
          exact f t a i j (Fin.castSucc_lt_castSucc_iff.mp h)
    · intro t a i
      induction i using Fin.lastCases with
      | last => simp
      | cast i =>
        rw [push_old,push_old]
        exact m t a i
  · rintro ⟨A,f,m⟩
    refine ⟨fun t => drop (A t),?_,?_⟩
    · intro t a i j h
      rw [← on_old F t,drop_eq,drop_eq]
      exact f t a _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)
    · exact fun t a i => m t a i.castSucc

def more : (d : ℕ) → ℕ → Graph (n+d)
  | 0 => F
  | d+1 => isolated (more d)

theorem enlarge (d : ℕ) : Steps F k r ↔ Steps (more F d) (k+d) r := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih.trans (add_one _)

end Twin.RankPath

namespace Twin.RankPath
open Series
variable {n k r : ℕ} (F : ℕ → Graph n) (s : Spec)

def universal (d t : ℕ) : Graph (n+d) := fun i j =>
  if h : i.val < n ∧ j.val < n then F t ⟨i.val,h.1⟩ ⟨j.val,h.2⟩ else true

theorem room (d : ℕ) (hk : 2 ≤ k) : Has s F k r ↔ Has s (universal F d) k r := by
  let e : Fin n ↪o Fin (n+d) := Fin.castAddOrderEmb d
  have f : restrictGraph e (universal F d) = F := by
    funext t i j
    exact dif_pos ⟨i.isLt,j.isLt⟩
  rw [← f] -- rewrite only the source on the left below
  conv_rhs => rw [f]
  symm
  apply restrict_iff
  intro t _ U c g i b
  have size : 1 < Fintype.card U := by rw [Fintype.card_coe,c]; omega
  obtain ⟨⟨j,h⟩,a⟩ := Fintype.exists_ne_of_one_lt_card size ⟨i,b⟩
  have ne : j ≠ i := fun w => a (Subtype.ext w)
  have low : i.val < n := by
    by_contra y
    rcases lt_or_gt_of_ne ne with l|l
    · exact g _ _ l (dif_neg (fun u => y u.2)) h b
    exact g _ _ l (dif_neg (fun u => y u.1)) b h
  exact ⟨⟨i.val,low⟩,rfl⟩

def add (k d : ℕ) := universal (more F d) ((k+d)*s.m)
def padded (s : Spec) (n k d : ℕ) := n+d+(k+d)*s.m

theorem sufficient (n k d : ℕ) : (k+d)*s.m ≤ Wrap.slots (padded s n k d) (k+d) := by
  unfold Wrap.slots padded
  omega

theorem add_iff (d : ℕ) (hd : 2 ≤ d) (hr : 0 < r) :
    Has s F k r ↔ Has s (add F s k d) (k+d) r := by
  exact ((iff s hr).trans ((enlarge F d).trans (iff s hr).symm)).trans (room _ _ _ (by omega))

end Twin.RankPath
