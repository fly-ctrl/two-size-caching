import Twin.BinaryChoice

namespace Twin.Binary
open Finset Poly
section

variable {s : Spec} {F : File} {t : ℕ} {m : Option Bool} {b : Bool}

theorem cached (e : Enough s F.n t) (r : Enough s F.m t) :
    (lowerFile F t).Cache s b ↔ F.Cache s b := by
  rw [File.Cache,File.Cache,full e]
  apply and_congr_right
  intro _
  apply and_congr_right
  rintro ⟨w,h⟩
  apply exists_congr
  intro _
  apply exists_congr
  intro x
  exact and_congr (stay (W:=F.W.input w) e h) (paid (W:=F.W.input w) r)

theorem static (e : Enough s F.n t) (r : Enough s F.m t) :
    Relay.placed s b (lowerFile F t) ↔ Relay.placed s b F := by
  rw [Relay.placed,Relay.placed,full e]
  apply and_congr_right
  intro _
  apply and_congr_right
  rintro ⟨w,h⟩
  apply exists_congr
  intro _
  apply exists_congr
  intro x
  rw [exists_and_left,exists_and_left,exists_and_right,exists_and_right]
  exact and_congr (stay (W:=F.W.input w) e h)
    (and_congr (locate_all (W:=F.W.input w) e h) (paid (W:=F.W.input w) r))

theorem preserves (e : Enough s F.n t) (r : Enough s F.m t) :
    target s m b (lowerFile F t) ↔ target s m b F := by
  cases m <;> cases b
  · exact path e
  · exact ordered e
  · exact cached e r
  exact static e r

end
end Twin.Binary
