import Twin.DayRank

namespace Twin.Calendar

def compress (x : ℕ) := if 6 ≤ x%10 then x/10*10+6 else x
def serial (T Y t x : ℕ) :=
  if x%10=6 ∨ x%10=7 then T-t
  else if x%10=0 ∨ x%10=2 ∨ 8 ≤ x%10 then T-t+Y else 0
def isEnd (x : ℕ) := x%10 < 4 ∨ 7 < x%10

variable {s : Spec} {n T t c l x : ℕ} {N : Net} {e : Job}

def code (N : Net) (T Y t : ℕ) (e : Job) (b : Bool) (x : ℕ) :=
  atom N t e=compress x ∧ reverseKey T e = serial T Y t x ∧
    (b=true ↔ isEnd x)

theorem code_flat (a : e.l < e.r) (h : e.i=10*c+5) (g : e.j=10*c+1) (b : Bool) :
    code N T s.y (if b then e.r else e.l) e b (if b then e.j else e.i) := by
  unfold code
  rw [atom_flat h g]
  unfold reverseKey compress serial isEnd
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte,false_iff,true_iff] <;> split_ifs <;> omega

theorem code_move (a : e.l < e.r) (h : e.i=10*(c+1)+4) (g : e.j=10*c+3) (b : Bool) :
    code N T s.y (if b then e.r else e.l) e b (if b then e.j else e.i) := by
  unfold code
  rw [atom_move h g]
  unfold reverseKey compress serial isEnd
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte,false_iff,true_iff] <;> split_ifs <;> omega

theorem code_tag (h : l+s.y ≤ T) (b z : Bool) :
    let e := tagJob s (mode N s) c l z
    code N T s.y (if b then e.r else e.l) e b (if b then e.j else e.i) := by
  dsimp only [code]
  rw [atom_tag]
  have p : 6 ≤ bit z ∧ bit z ≤ 7 := by unfold bit; split <;> omega
  have g := at_stop N s c l z
  have hy := s.hy
  have new (x : ℕ) (h : 6 ≤ x ∧ x ≤ 7) :
      10*c+6=compress (10*c+x) ∧
      (if 6 ≤ (10*c+x)%10 then T-l else 0) = serial T s.y l (10*c+x) ∧
      ¬isEnd (10*c+x) := by
    unfold compress serial isEnd
    split_ifs <;> omega
  have late (x v b : ℕ) (hx : 6 ≤ x ∧ x ≤ 7)
      (o : (b=v ∧ (b=0 ∨ b=2)) ∨ ((b=8 ∨ b=9) ∧ v=6)) :
      10*c+v=compress (10*c+b) ∧
      (if 6 ≤ (10*c+x)%10 then T-l else 0) = serial T s.y (l+s.y) (10*c+b) ∧
      isEnd (10*c+b) := by
    unfold compress serial isEnd
    split_ifs <;> omega
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,tagJob,at_birth,false_iff]
    exact new _ p
  simp only [↓reduceIte,tagJob,true_iff]
  have gg : (old (mode N s) c (l+s.y) z=group N c (l+s.y) l ∧
       (old (mode N s) c (l+s.y) z=0 ∨ old (mode N s) c (l+s.y) z=2)) ∨
      ((old (mode N s) c (l+s.y) z=8 ∨ old (mode N s) c (l+s.y) z=9) ∧
       group N c (l+s.y) l=6) := by
    dsimp only at g
    cases z <;> simp only [Bool.false_eq_true,↓reduceIte] at * <;> omega
  exact late _ _ _ p gg

theorem Aligned.codes (a : Aligned s n T N) (i : (tagged N s n T).Id × Bool) :
    code N T s.y (day (tagged N s n T) i) ((tagged N s n T).job i.1) i.2
      (slot (tagged N s n T) i) := by
  rcases i with ⟨i|⟨⟨c,l⟩,z⟩,b⟩
  · rcases a.street i with ⟨c,_,_,h,g⟩|⟨c,_,_,h,g⟩
    · exact code_flat (a.good.bounds i).2.1 h g b
    exact code_move (a.good.bounds i).2.1 h g b
  exact code_tag (c:=c.val+1) (l:=l.val) (by omega) b z

theorem compress_lex {y Y : ℕ} (g : 0 < Y) (h : x ≤ y) (T t : ℕ) :
    compress x < compress y ∨ compress x = compress y ∧
      (serial T Y t x < serial T Y t y ∨ serial T Y t x = serial T Y t y ∧
        (x=y ∨ (x+1=y ∧ (x%10=6 ∨ x%10=8)))) := by
  unfold compress serial
  split_ifs <;> omega

end Twin.Calendar
