import Twin.PaceAgenda

namespace Twin.Pace
open Finset Poly
noncomputable section

open Series Reduction Sequence
variable {n k r : ℕ} (s : Spec) (F : ℕ → Graph n)

def result (k r : ℕ) : Want → File
  | .path => sheet (network s F k r).num (route s F k r) (k*s.L) (score s F k r)
  | .cache false => ⟨output s F k r,k*s.L,cheap s F k r⟩
  | .cache true => ⟨(output s F k r).expand s,k*s.L+s.b,Series.full s F k r⟩

def extra (s : Spec) : Want → ℕ
  | .cache true => s.b
  | _ => 0

theorem capacity (k r : ℕ) (w : Want) :
    (result s F k r w).C=k*s.L+extra s w := by
  cases w with
  | path => rfl
  | cache b => cases b <;> rfl

theorem both (hn : 0<n) (hr : 0<r) :
    present s (route s F k r) := by
  unfold route network
  have h : blocks s F k 0 r ≠ [] := by
    cases r with
    | zero => omega
    | succ r =>
      rw [blocks]
      simp [Series.nonempty]
  cases e : blocks s F k 0 r with
  | nil => contradiction
  | cons M A => exact net_present _ _ hn

theorem equivalence (hn : 0<n) (hk : 0<k) (hr : 0<r) (w : Want) :
    Has s F k r ↔ w.language s (result s F k r w).code := by
  have g := both s (k:=k) F hn hr
  have v := cap_good s k hk
  obtain ⟨a,b,c,d⟩ := lists s F k r hn hr
  have e : output s F k r = Wire.encode (indices s F k r).input (network s F k r).num :=
    (valid s F k r).emit_eq
  cases w with
  | path => exact (path_iff s F k r hr).trans (flow_iff s _ (indices _ _ _ _) g v).symm
  | cache m =>
    simp only [Want.language,caching,language_code,File.Cache]
    cases m
    · rw [c,result]
      have h : (File.mk (output s F k r) (k*s.L) (cheap s F k r)).full s := by
        rw [e]
        exact encoded_full _ _ (indices _ _ _ _) g v
      exact ⟨fun z => ⟨h,a,z⟩,fun z => z.2.2⟩
    · rw [d,result]
      have h : (File.mk ((output s F k r).expand s) (k*s.L+s.b) (Series.full s F k r)).full s := by
        rw [e,Wire.expand_eq _ (indices s F k r)]
        exact encoded_full _ _ (indices _ _ _ _).expanded (padded g) (Nat.le_add_left _ _)
      exact ⟨fun z => ⟨h,b,z⟩,fun z => z.2.2⟩

end
end Twin.Pace
