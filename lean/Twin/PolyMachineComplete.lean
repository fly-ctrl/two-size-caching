import Twin.PolyPanel

namespace Twin.Poly
open Finset
section

variable {D D' D'' : Type} {R : D → Env} {S : D' → Env} {U : D'' → Env}

namespace TM

theorem complete {M : Machine} {d : ℕ} {x : Data} (p : M.accepts x (within d x)) :
    (tableau M d).accept x := by
  let T := within d x
  let N := width x T
  obtain ⟨h,v⟩ := p
  obtain ⟨b,z,y⟩ := moves v
  let w := panel h b z T N
  refine ⟨w,(flatten _ _ _ _).mpr ⟨panel_bound v (fun t => ⟨(y t).1,(y t).2.1⟩) N,?_⟩⟩
  intro t a i k
  apply (local_iff _ _ _ _ _ _ _).mpr
  obtain ⟨q,c,r,l,e,u⟩ := recover (N:=N) (h:=h) (b:=b) (d:=z) a
  unfold w
  rw [q,c,u _ k,r,l,e]
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    rw [v.1]
    exact ⟨rfl,rfl,rfl⟩
  · intro g
    rw [g]
    exact v.2.2
  intro g
  obtain ⟨q',c',_,_,_,u'⟩ := recover (N:=N) (h:=h) (b:=b) (d:=z) (t:=t+1) (T:=T) g
  rw [q',c',u' _ k]
  obtain ⟨f,j,m⟩ := (y t).2.2 g
  exact ⟨fun h => congrArg _ h,f,j,m i⟩

theorem accepts_iff (M : Machine) (d : ℕ) (x : Data) :
    M.accepts x (within d x) ↔ (tableau M d).accept x := by
  refine ⟨complete,?_⟩
  rintro ⟨w,h⟩
  exact ((flatten _ _ _ _).mp h).2.sound

end TM

end
end Twin.Poly
