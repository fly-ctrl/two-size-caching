import Twin.PolyPathData

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

open Reduction Sequence
variable (s : Spec) {n : ℕ} (G : Graph n) (k : ℕ)

def present (s : Spec) {I : Type} (L : Line I) :=
  (∃ i, L.size i=s.a) ∧ ∃ i, L.size i=s.b

theorem net_present {M : Finset (Fin n)} (A : Tests n) (hn : 0<n) :
    present s ((build s 0 (M::A)).splitLine (n+1)) := by
  rw [build]
  exact ⟨⟨.inr (.inl (.inr ())),rfl⟩,⟨.inl ⟨⟨0,hn⟩,⟨0,s.h_pos⟩⟩,rfl⟩⟩

theorem path_present (hn : 0<n) : present s (path s G k) := by
  unfold path Reduction.net
  cases e : tests s G k with
  | nil =>
    have h := blank_mem s G k
    rw [e] at h
    simp at h
  | cons M A => exact net_present _ _ hn

theorem cap_good (hk : 0<k) : s.b≤cap s k :=
  s.b_le.trans (Nat.le_mul_of_pos_left _ hk)

variable {I : Type} [Fintype I] {L : Line I} {C Z : ℕ}
theorem info (d : Number I) (h : present s L) (v : s.b≤C) :
    (sheet d L C Z).full s := by
  obtain ⟨⟨i,p⟩,⟨j,q⟩⟩ := h
  exact ⟨v,List.mem_ofFn.mpr ⟨d.bij i,by rw [d.bij.symm_apply_apply,p]⟩,
    List.mem_ofFn.mpr ⟨d.bij j,by rw [d.bij.symm_apply_apply,q]⟩⟩

theorem flow_iff (d : Number I) (w : L.Word s) (h : present s L) (v : s.b≤C) :
    flow s (sheet d L C Z).code ↔ L.PathYes s C Z := by
  obtain ⟨p,g⟩ := table d L C Z
  rw [flow,language_code]
  change (File.full _ _ ∧ _ ∧ _ ∧ (sheet d L C Z).line.PathYes s C Z) ↔ _
  have e : (sheet d L C Z).W.trace.length=(sheet d L C Z).n*2 := by
    simp [sheet,catalog,File.n,Nat.mul_two]
  exact ⟨fun y => g.symm.map C Z y.2.2.2,
    fun y => ⟨info s d h v,e,g.word w,g.map C Z y⟩⟩

theorem encoded_full (d : Number I) (w : L.Word s) (h : present s L) (v : s.b≤C) :
    (File.mk (Wire.encode w.input d) C Z).full s := info s (Z:=Z) d h v

theorem padded {s : Spec} (h : present s L) : present s (L.pad s) :=
  ⟨h.1.imp' Sum.inl (fun _ q => q),h.2.imp' Sum.inl (fun _ q => q)⟩

end
end Twin.Poly

