import Twin.SeamHarbor

namespace Twin.Seam
open Finset Capsule Row
noncomputable section

variable {N : Net} {s : Spec} {T C : ℕ} {p q : N.Pick}

/-- All ordinary requests close by column two and open at two. -/
structure Regular (s : Spec) (N : Net) (T : ℕ) (p : N.Pick) : Prop where
  order : N.Ordered s 3 T
  columns : ∀ i,(N.job i).i=2 ∧ (N.job i).j≤2
  spans : ∀ i,(N.job i).r-(N.job i).l≤s.time (N.job i).d
  long : ∀ i,p i≠true → (N.job i).r-(N.job i).l=s.time (N.job i).d ∧ (N.job i).j=2

theorem regular {N : Net} (a : Gap.Pair.Straight N s T) (p) : Regular s N T p := by
  refine ⟨⟨a.good.bounds,?_,a.good.sizes⟩,?_,fun i => (a.good.span i).le,
    fun i _ => ⟨a.good.span i,(a.posts i).2⟩⟩
  · intro i
    have := a.posts i
    omega
  intro i
  exact ⟨(a.posts i).1,(a.posts i).2.le⟩

theorem Regular.add {M : Net} {u : M.Pick} (a : Regular s N T p) (b : Regular s M T u) :
    Regular s (N.plus M) T (Sum.elim p u) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · rintro (i|j)
    · exact a.order.bounds i
    exact b.order.bounds j
  · rintro (i|j)
    · exact a.order.cols i
    exact b.order.cols j
  · rintro (i|j)
    · exact a.order.sizes i
    exact b.order.sizes j
  · rintro (i|j)
    · exact a.columns i
    exact b.columns j
  · rintro (i|j)
    · exact a.spans i
    exact b.spans j
  rintro (i|j)
  · exact a.long i
  exact b.long j

abbrev rail (s : Spec) (T : ℕ) : Bundle T :=
  ⟨fun _ => s.h,fun i => ⟨i.val,3,i.val+1,1,s.b⟩⟩

abbrev deck (N : Net) (s : Spec) (T : ℕ) := N.plus (rail s T).net

def keep (s : Spec) (T : ℕ) (p : N.Pick) : (deck N s T).Pick :=
  Sum.elim p (Gap.all _)

theorem deck_order (a : Regular s N T p) : (deck N s T).Ordered s 3 T := by
  constructor
  · rintro (i|j)
    · exact a.order.bounds i
    exact ⟨Nat.zero_le _,Nat.lt_succ_self j.1.val,j.1.isLt⟩
  · rintro (i|j)
    · exact a.order.cols i
    exact ⟨le_rfl,by change 1≤3;decide⟩
  rintro (i|j)
  · exact a.order.sizes i
  exact .inr rfl

theorem rail_level (s : Spec) (t : Fin T) :
    (rail s T).net.level (Gap.all _) t.val=s.L :=
  (Gap.short_level s.b 1 (fun _ : Fin T => s.h) t).trans s.b_mul_h

end
end Twin.Seam
