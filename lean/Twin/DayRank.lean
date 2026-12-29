import Twin.Neighbors

namespace Twin.Calendar
open Net

def reverseKey (T : ℕ) (e : Job) := if 6 ≤ e.i%10 then T-e.l else 0

def score (N : Net) (T t : ℕ) (e : Job) :=
  atom N t e * (T+1) + reverseKey T e

def localOrder (N K : Net) (T t : ℕ) :=
  Rank.key (fun i => score N T t (K.job i)) K.num

variable {N K : Net} {s : Spec} {n T t w : ℕ}

theorem rank_cmp {I : Type} [Fintype I] {i j : I} {F : I → ℕ} {a : Number I} :
    Rank.key F a i < Rank.key F a j ↔
      F i < F j ∨ F i=F j ∧ a.code i < a.code j := by
  constructor
  · intro h
    rcases lt_trichotomy (F i) (F j) with g|g|g
    · exact Or.inl g
    · unfold Rank.key at h
      rw [g] at h
      exact Or.inr ⟨g,Nat.lt_of_add_lt_add_left h⟩
    exact (asymm h (Rank.lift F a g)).elim
  rintro (h|⟨e,l⟩)
  · exact Rank.lift F a h
  unfold Rank.key;rw [e];exact Nat.add_lt_add_left l _

theorem local_cmp {i j : K.Id} :
    localOrder N K T t i < localOrder N K T t j ↔
      atom N t (K.job i) < atom N t (K.job j) ∨
      atom N t (K.job i) = atom N t (K.job j) ∧
      (reverseKey T (K.job i) < reverseKey T (K.job j) ∨
       reverseKey T (K.job i) = reverseKey T (K.job j) ∧ K.num.code i < K.num.code j) := by
  have b (i : K.Id) : reverseKey T (K.job i) < T+1 := by unfold reverseKey; split <;> omega
  rw [localOrder,rank_cmp]
  unfold score
  rcases lt_trichotomy (atom N t (K.job i)) (atom N t (K.job j)) with h|h|h
  · have := Rank.radix (b:=reverseKey T (K.job j)) h (b i)
    omega
  · rw [h]; omega
  have := Rank.radix (b:=reverseKey T (K.job i)) h (b j)
  omega

abbrev tagged (N : Net) (s : Spec) (n T : ℕ) := cover s n T (mode N s) N

theorem Aligned.slices (a : Aligned s n T N) :
    Slices (tagged N s n T) (localOrder N (tagged N s n T) T) := by
  constructor
  · exact fun _ => Rank.key_inj _ _
  intro t i j x y
  have e := a.align x y
  dsimp only [agree] at e
  rw [local_cmp,local_cmp]
  unfold tagged
  rw [e.1,e.2]
  exact id

theorem place_cmp {i j : K.Id × Bool}
    (e : day K i = day K j) (h : place K w i < place K w j) :
    slot K i ≤ slot K j ∧
    (slot K i = slot K j → i.2=j.2 → K.num.code i.1 < K.num.code j.1) := by
  have z : Rank.key (K.tag w) K.num.events i < Rank.key (K.tag w) K.num.events j := by
    rcases lt_trichotomy (Rank.key (K.tag w) K.num.events i)
        (Rank.key (K.tag w) K.num.events j) with g|g|g
    · exact g
    · have q := Rank.key_inj _ _ g
      subst j; exact (lt_irrefl _ h).elim
    exact (asymm h (Rank.mono _ _ g)).elim
  rw [rank_cmp] at z
  have tag_eq (i : K.Id × Bool) :
      K.tag w i = 2*(day K i*(w+1) + slot K i)+(if i.2 then 0 else 1) := by
    simp only [tag,day,slot];split <;> omega
  rw [tag_eq i,tag_eq j,e] at z
  change _ ∨ _ ∧ 2*K.num.code i.1+(if i.2 then 1 else 0) <
    2*K.num.code j.1+(if j.2 then 1 else 0) at z
  constructor
  · split_ifs at z <;> omega
  intro eq d
  rw [d,eq] at z
  omega

end Twin.Calendar
