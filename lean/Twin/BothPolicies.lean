import Twin.CalendarNet

namespace Twin.Calendar
open Net Series
variable {n : ℕ} (s : Spec) (A : Tests n) (k : ℕ)

def wire := (net s A).emit (width n)
def budget := (path s A).budget s (target s A k)

structure Decisions (P : Prop) : Prop where
  twice : (wire s A).Twice s
  path_iff : P ↔ (path s A).PathYes s (k*s.L) (target s A k)
  optional : P ↔ (wire s A).CacheYes s false (k*s.L) (budget s A k)
  forced : P ↔ (wire s A).CacheYes s true (k*s.L+s.b) (budget s A k)

theorem both {P : Prop}
    (l : P → ∃ S, S.card = k ∧ Ready s k S A)
    (r : ∀ X Y, Visits s (k*s.L) A X Y → P) : Decisions s A k P := by
  have a := word s A
  have ne := identities s A
  have w : wire s A = Wire.encode a.input (net s A).num := (net_good s A).emit_eq
  have p : P → (path s A).PathYes s (k*s.L) (target s A k) := by
    intro e
    obtain ⟨S,c,b⟩ := l e
    exact to_path b c
  have g : (path s A).PathYes s (k*s.L) (target s A k) →
      a.input.CacheYes s true (k*s.L+s.b) (budget s A k) := by
    rintro ⟨f,i,m⟩
    exact (a.cache_iff ne _ _ _).mpr ⟨f,a.temp i,m⟩
  have h : a.input.CacheYes s true (k*s.L+s.b) (budget s A k) → P := by
    intro d
    obtain ⟨f,i,m⟩ := (a.cache_iff ne _ _ _).mp d
    obtain ⟨X,Y,t⟩ := extract i m
    exact r X Y t
  have e := Iff.intro p (h ∘ g)
  constructor
  · rw [w]; exact Wire.twice a.input_twice _
  · exact e
  · rw [w,← Wire.iff_cache];exact e.trans (a.bypass ne _ _).symm
  · rw [w,← Wire.iff_cache];exact ⟨g ∘ p,h⟩

theorem independent (G : Graph n) :
    Decisions s (Reduction.tests s G k) k (G.Independent k) := by
  apply both
  · rintro ⟨S,c,g⟩
    exact ⟨S,c,Ready.same c (g.ok.copies _)⟩
  intro X Y a
  obtain ⟨S,c,f,_⟩ := a.solve
  exact ⟨S,c,f⟩

theorem changes (F : ℕ → Graph n) {r : ℕ} (hr : 0 < r) :
    Decisions s (blocks s F k 0 r) k (Has s F k r) := by
  apply both
  · rintro ⟨S,q⟩
    exact ⟨S 0,(q.localSet 0 le_rfl (by omega)).1,from_legal q hr⟩
  intro X Y a
  obtain ⟨S,t,_⟩ := a.legal hr
  exact ⟨S,t⟩

theorem clique {v : ℕ} (G : Chain k v) {r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    Decisions s (blocks s (G.small s r) (4*k) 0 r) (4*k) (G.Clique r) := by
  rw [G.compact_iff s r hk hr]
  exact changes s _ _ hr

end Twin.Calendar
