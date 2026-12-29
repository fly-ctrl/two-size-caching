import Twin.Separation

namespace Twin
variable {I J : Type} [Fintype I] [Fintype J]

def Number.prod (a : Number I) (b : Number J) : Number (I × J) where
  code := fun (i,j) => a.code i * Fintype.card J + b.code j
  bound := by
    rintro ⟨i,j⟩
    rw [Fintype.card_prod]
    exact (Rank.radix (b:=0) (a.bound i) (b.bound j)).trans_le (by omega)
  unique := by
    rintro ⟨i,j⟩ ⟨k,l⟩ e
    dsimp only at e
    rcases lt_trichotomy (a.code i) (a.code k) with h|h|h
    · exact ((Rank.radix (b:=b.code l) h (b.bound j)).ne e).elim
    · rw [h] at e
      exact Prod.ext (a.unique h) (b.unique (Nat.add_left_cancel e))
    exact ((Rank.radix (b:=b.code j) h (b.bound l)).ne e.symm).elim

namespace Echo
open Line
variable {s : Spec} {L : Line I} {C z d R : ℕ} {P : Prop}

def serial (d R : ℕ) (c : Number I) : Number (Id I d R) :=
  c.sum (c.events.prod ((Number.fin R).prod (Number.fin d)))

def file (d R : ℕ) (a : L.Word s) (c : Number I) :=
  Wire.encode (word d R a).input (serial d R c)

def many (t C : ℕ) := t*(C+1)+1
def copies (s : Spec) := (s.b*s.ca+(s.cb*s.a-1))/(s.cb*s.a)

theorem enough_copies (s : Spec) : Enough s (copies s) := by
  rw [enough_iff,mul_assoc]
  let v := s.cb*s.a
  let x := s.b*s.ca
  have hv : 0 < v := Nat.mul_pos s.hcb s.ha
  let t := x+(v-1)
  have b := Nat.mod_add_div t v
  have u := Nat.mod_lt t hv
  change x ≤ t/v*v
  rw [mul_comm]
  unfold t at *
  omega

theorem ratio (s : Spec) (C t : ℕ) :
    t * width s (many t C) C ≤ (t+1) * ((many t C-1)*s.b) := by
  have r : C ≤ C*s.b := Nat.le_mul_of_pos_right C s.hb
  unfold many width
  rw [Nat.add_sub_cancel]
  nlinarith [Nat.mul_le_mul_left t r]

theorem file_length (d R : ℕ) (a : L.Word s) (c : Number I) :
    (file d R a c).trace.length = (Fintype.card I*2)*(1+R*(d+d)) := by
  simp only [file,Wire.encode,List.length_ofFn,Word.input,length_eq]
  rfl

structure Shared (s : Spec) (P : Prop) (M : Line I) (w : Wire)
    (t C z : ℕ) (y : I → ℝ) : Prop where
  word : M.Word s
  distance : ∃ W, t*C ≤ (t+1)*W ∧ w.Distant W
  window : ∀ f, M.Window s (fun p => M.Possible f p C) z P
  costs : ∀ f, w.TwoBills s f C (M.budget s z) P
  coordinates : ∀ i, y i = 0 ∨ y i = (s.a:ℝ) ∨ y i = (s.b:ℝ)
  fractional : ∃ i, M.size i = s.b ∧ y i = (s.a:ℝ)
  optimum : ∀ f, M.opt s (M.relax f C) z y

theorem extend {N : Net} {w : ℕ} {y : N.Id → ℝ} (h : Gap.Target s P N w C z y)
    (t : ℕ) :
    let L := N.splitLine w
    let d := many t C
    let R := copies s
    Shared s P (line d R L s) (file d R h.word N.num) t
      (width s d C) (z+totalFee s N.Id d R) (together s d R y) := by
  have g := (enough_copies s).covered
  have hd : 0 < many t C := Nat.succ_pos _
  refine ⟨word _ _ h.word,⟨_,ratio s C t,(word _ _ h.word).as_list _ (distant h.word g.1)⟩,
    fun f => transfer h.word f hd g h.path,
    fun f => (transfer h.word f hd g h.path).bills _ _,?_,?_,
    fun f => optimal h.word f hd g.1 (enough_copies s) h.optimum⟩
  · rintro (i|j)
    · exact h.coordinates i
    exact Or.inr (Or.inr rfl)
  obtain ⟨i,b,e⟩ := h.fractional
  exact ⟨.inl i,b,e⟩

theorem Shared.iff {y : I → ℝ} {w : Wire} {t : ℕ} (h : Shared s P L w t C z y) :
    (P ↔ L.PathYes s C z) ∧ ∀ f, P ↔ w.CacheYes s f C (L.budget s z) := by
  have a := h.window false
  simp only [h.word.optional_iff] at a
  exact ⟨a.path,fun f => (h.costs f).iff⟩

end Echo
end Twin
