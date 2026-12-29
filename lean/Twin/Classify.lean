import Twin.Enlarge

/-!
Main combined result. Add a constant number of independent columns and
as many blocked columns as needed. No lower bound on the input cardinality
or the original parameter is assumed in the independent-set result.
-/
namespace Twin.Gap
open Line Series RankPath

def Finish (s : Spec) {n : ℕ} (F : ℕ → Graph n) (P : Prop) (k r d T : ℕ)
    (N : Net) (R : N.Pick) :=
  Branch.Total (RankPath.add F s k d) s P (k+d) r N T R (sufficient s n k d)

structure Family (s : Spec) (d T : ℕ) : Prop where
  constant : 2 ≤ d
  ready : ∀ k, ∃ (N : Net) (R Q : N.Pick),
    Panel s (k+d) (least s) T N R Q ∧
    N.count ≤ d + T*((k+d)*s.L)

theorem construct (s : Spec) : ∃ d T, Family s d T := by
  obtain ⟨A,T,c⟩ := realize (minimum s).2 (minimum s).1
  let d := A.work.count+2
  refine ⟨d,T,Nat.le_add_left _ _,fun k => ?_⟩
  obtain ⟨N,R,Q,h,l⟩ := make_panel_bounded (k:=k+d) c (Nat.le_add_left _ _)
  exact ⟨N,R,Q,h,l.trans (Nat.add_le_add_right (Nat.le_add_right _ _) _)⟩

theorem compile (s : Spec) :
    ∃ d T, 2 ≤ d ∧ ∀ k, ∃ (N : Net) (R : N.Pick),
      N.count ≤ d + T*((k+d)*s.L) ∧
      ∀ {n : ℕ} (F : ℕ → Graph n) (r : ℕ) (P : Prop), 0 < r → (P ↔ Has s F k r) →
        Finish s F P k r d T N R := by
  obtain ⟨d,T,e⟩ := construct s
  refine ⟨d,T,e.constant,fun k => ?_⟩
  obtain ⟨N,R,Q,u,b⟩ := e.ready k
  refine ⟨N,R,b,?_⟩
  intro n F r P hr a
  exact Branch.total _ u (e.constant.trans (Nat.le_add_left _ _)) hr _
    (a.trans (add_iff F s d e.constant hr))

theorem independent (s : Spec) :
    ∃ d T, 2 ≤ d ∧ ∀ k, ∃ (N : Net) (R : N.Pick),
      N.count ≤ d + T*((k+d)*s.L) ∧
      ∀ {n : ℕ} (G : Graph n),
        Finish s (fun _ => G) (G.Independent k) k 1 d T N R := by
  obtain ⟨d,T,h,e⟩ := compile s
  refine ⟨d,T,h,fun k => ?_⟩
  obtain ⟨N,R,b,a⟩ := e k
  exact ⟨N,R,b,fun G => a _ 1 _ (by decide) (Wrap.singleton s k G)⟩

theorem chained (s : Spec) :
    ∃ d T, 2 ≤ d ∧ ∀ q, 0 < q → ∃ (N : Net) (R : N.Pick),
      N.count ≤ d + T*((4*q+d)*s.L) ∧
      ∀ {v : ℕ} (C : Chain q v) (r : ℕ), 0 < r →
        Finish s (C.small s r) (C.Clique r) (4*q) r d T N R := by
  obtain ⟨d,T,h,e⟩ := compile s
  refine ⟨d,T,h,fun q hq => ?_⟩
  obtain ⟨N,R,b,a⟩ := e (4*q)
  exact ⟨N,R,b,fun C r hr => a _ r _ hr (C.compact_iff s r hq hr)⟩

end Twin.Gap
