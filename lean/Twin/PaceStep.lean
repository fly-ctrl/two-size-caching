import Twin.PaceStation

namespace Twin.Pace
open Finset Poly
noncomputable section

namespace Desk

namespace Machine
variable {M : Machine} {x : Seed}

theorem local_advance {c d : Config} (h : M.step x c d) (i : ℕ) :
    M.link x i (record x c i) (record x d i) := by
  obtain ⟨r,e,a,b,u,rfl,_⟩ := h
  constructor
  · intro k
    change i=x.group c.work at k
    subst i
    refine Or.inr ⟨r,e,a,b,?_,(after x c r).symm,?_⟩
    · change x.word c.mem _ / x.mask _ % 2=r.bit.toNat
      rw [x.read,u]
    exact x.write _ _ _
  intro k
  exact x.untouched k _ _

theorem room {e : ℕ → Config} (a : M.parked x e) {t : ℕ}
    (h : t≤x.T) : x.room (e t) := by
  induction t with
  | zero => rw [a.1]; exact ⟨Nat.zero_le _,Nat.mul_pos x.many x.wide⟩
  | succ t ih =>
    rcases a.2.1 t h with v | ⟨r,_,_,_,_,_,v⟩
    · rw [v]
      exact ih (by omega)
    exact v

def limit (M : Machine) := M.start + M.rules.toFinset.sup Rule.new + 1

theorem state_lt {e : ℕ → Config} (a : M.parked x e) {t : ℕ}
    (h : t≤x.T) : (e t).state < M.limit := by
  induction t with
  | zero => rw [a.1]; simp only [first,limit]; omega
  | succ t ih =>
    rcases a.2.1 t h with v | ⟨r,k,_,_,_,v,_⟩
    · rw [v]
      exact ih (by omega)
    rw [v]
    have z : r.new≤M.rules.toFinset.sup Rule.new := le_sup (List.mem_toFinset.mpr k)
    simp only [Config.perform,limit]
    omega

def panels (x : Seed) (e : ℕ → Config) (t : ℕ) : Panel x := fun i => record x (e t) i.val
theorem verify {e : ℕ → Config} (a : M.parked x e) :
    M.Checks x (panels x e) := by
  refine ⟨?_,fun _ _ _ _ => rfl,?_⟩
  · intro t h i
    obtain ⟨u,b⟩ := room a h
    refine ⟨u,x.g_lt.mpr b,?_,?_⟩
    · rintro rfl
      simp only [panels,record,a.1,header_first,true_and]
      exact x.clear _
    rintro rfl
    exact a.2.2
  intro t h i
  rcases a.2.1 t h with z|z
  · simp only [panels,z]
    exact quiet _ _ _ _
  exact local_advance z i.val

end Machine

end Desk

end
end Twin.Pace
