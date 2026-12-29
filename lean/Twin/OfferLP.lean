import Twin.TwinPoint

namespace Twin.Calendar
open Net
variable {n : ℕ} (s : Spec) (A : Tests n) (k : ℕ)

def portions (i : (net s A).Id) :=
  if mask s A i = true ∧ ∃ v ∈ Reduction.leading s (n:=n) k,
    ((net s A).job i).i / 10 = v.val+1 then s.a else 0

def lpList := (net s A).num.list (portions s A k)

theorem represents (h : k*s.m ≤ n) :
    (net s A).num.readUnits (lpList s A k) = point s A k h := by
  rw [lpList,Number.read_list]
  funext i
  simp only [point,ticket,portions,Reduction.leading_eq s k h]
  change ((if mask s A i=true ∧ ∃ v ∈ Reduction.activeSet s k h, ((net s A).job i).i/10=v.val+1 then s.a else 0 : ℕ):ℝ) = if mask s A i=true ∧
    ∃ v ∈ Reduction.activeSet s k h, ((net s A).job i).i/10=v.val+1 then (s.a:ℝ) else 0
  split <;> simp

theorem fraction (h : k*s.m ≤ n) (z : 0 < k) :
    ∃ i, 0 < point s A k h i ∧ point s A k h i < (path s A).size i := by
  have w : 0 < k*s.m := Nat.mul_pos z s.m_pos
  let v : Fin n := ⟨0,by omega⟩
  have m : v ∈ Reduction.activeSet s k h := by
    rw [← Reduction.leading_eq s k h]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩
  let r : (rest s n 0).Id := ⟨v,⟨0,s.h_pos⟩,⟨0,(pause_tile s).many⟩⟩
  let i : (net s A).Id := .inl (.inl (.inl r))
  have p : mask s A i=true := by change decide ((0:ℕ)=0)=true;decide
  have c : ((fold (net s A)).job i).i=v.val+1 := by change (10*(0+1)+5)/10=0+1;decide
  have y : point s A k h i = s.a := if_pos ⟨p,v,m,c⟩
  refine ⟨i,?_⟩
  rw [y]
  exact ⟨Nat.cast_pos.mpr s.ha,Nat.cast_lt.mpr s.hab⟩

/-- Executable, one output for both policies. Ordered by construction ID. -/
def instanceData :=
  (wire s A,k*s.L,k*s.L+s.b,budget s A k,target s A k,lpList s A k)

theorem Decisions.lp {s : Spec} {A : Tests n} {k : ℕ} {P : Prop}
    (a : Decisions s A k P) (h : k*s.m ≤ n) (e : ∅ ∈ A) :
    let L := path s A
    let y := (net s A).num.readUnits (lpList s A k)
    (P ↔ ∃ p, L.LP (k*s.L) (L.units p) ∧ L.profit s (L.units p) = L.profit s y) ∧
    (P ↔ ∃ p, L.forcedLP (k*s.L+s.b) (L.units p) ∧ L.profit s (L.units p) = L.profit s y) := by
  dsimp only
  rw [represents s A k h]
  obtain ⟨_,o,b⟩ := certifies s A k h e
  have g : P ↔ ∃ p, (path s A).Possible true p (k*s.L+s.b) ∧
      target s A k ≤ (path s A).value s p := by
    have d := a.forced
    rw [wire,(net_good s A).emit_eq,← Wire.iff_cache] at d
    exact d.trans ((word s A).cache_iff (identities s A) _ _ _)
  constructor
  · rw [a.path_iff,Line.PathYes]
    apply exists_congr
    intro p
    have l := o.2.2 ((path s A).units p)
    rw [Line.binary,(word s A).binary_profit] at l
    rw [Line.binary,(word s A).binary_profit,o.2.1,Nat.cast_inj]
    exact and_congr_right fun q => ⟨fun x => le_antisymm (Nat.cast_le.mp (l q)) x,fun x => x.ge⟩
  rw [g]
  apply exists_congr
  intro p
  have l := b.2.2 ((path s A).units p)
  rw [Line.forced_binary,(word s A).binary_profit] at l
  rw [Line.forced_binary,(word s A).binary_profit,b.2.1,Nat.cast_inj]
  exact and_congr_right fun q => ⟨fun x => le_antisymm (Nat.cast_le.mp (l q)) x,fun x => x.ge⟩

end Twin.Calendar
