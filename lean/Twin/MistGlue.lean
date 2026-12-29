import Twin.MistRule

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

variable {s : Spec} {n C w t u z : ℕ} {A B : Capsule.Board}
    {x : Vector A.N} {y : Vector B.N} {V U W H : Row (n+3)}
    {a b c : Rule} {need : Prop}

theorem rigid_sum {N M : Net} {h : Vector (N.plus M)}
    (l : N.Good s w t u) (r : M.Good s w u z)
    (tu : t<u) (uz : u<z)
    (p : rigid N (h ∘ Sum.inl) t u n a) (q : rigid M (h ∘ Sum.inr) u z n b)
    (k : need → ∀ i,i≤n → incoming M (h ∘ Sum.inr) u i=outgoing N (h ∘ Sum.inl) u i)
    (d : a.combine b c need) : rigid (N.plus M) h t z n c := by
  intro f g
  obtain ⟨p1,q1,v⟩ := Delta.split l r tu uz g
  have e : zeroIn (N.plus M) f t n ↔ zeroIn N (f ∘ Sum.inl) t n := by
    simp only [zeroIn,begin_sum r tu]
  have w' : zeroOut (N.plus M) f z n ↔ zeroOut M (f ∘ Sum.inr) z n := by
    simp only [zeroOut,end_sum l uz]
  have m : f=0 ↔ f ∘ Sum.inl=0 ∧ f ∘ Sum.inr=0 := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    rintro ⟨s1,s2⟩
    funext i
    rcases i with i|j
    · exact congrFun s1 i
    exact congrFun s2 j
  rw [e,w',m]
  apply d _ _ _ _ _ _ (p _ p1) (q _ q1) vacant vacant
  intro e'
  constructor
  · exact fun j i h' => (v i (k e' i h')).trans (j i h')
  exact fun j i h' => (v i (k e' i h')).symm.trans (j i h')

theorem Tile.stack (p : Tile A x C t u n V W a) (q : Tile B y C u z n H U b)
    (l : A.N.Good s w t u) (r : B.N.Good s w u z)
    (tu : t<u) (uz : u<z) (d : a.combine b c need)
    (g : below W H) (k : need → W=H) :
    Tile (A.plus B) (Sum.elim x y) C t z n V U c := by
  have j (i) : incoming B.N y u i≤outgoing A.N x u i := by
    rw [p.line.2.2]
    exact (q.line.1 i).trans (by exact_mod_cast g i)
  let h : Vector (A.N.plus B.N) := Sum.elim x y
  refine ⟨p.box.add q.box,Saturated.join l r p.full q.full j,?_,
    rigid_sum (h:=h) l r tu uz p.proof q.proof ?_ d⟩
  · change rows _ h _ _ _ _ _
    simp only [rows,begin_sum r tu,end_sum l uz]
    exact ⟨p.line.1,p.line.2.1,q.line.2.2⟩
  intro e i hi
  change incoming B.N y u i=outgoing A.N x u i
  rw [p.line.2.2,q.line.2.1 i hi,k e]

variable {P Q : Block s (n+3)}
def Ink.join (p : Ink P C V W a) (q : Ink Q C H U b) (d : a.combine b c need)
    (g : below W H) (k : need → W=H) : Ink (P.seq Q) C V U c := by
  refine ⟨fun t => Sum.elim (p.fill t) (q.fill (t+P.duration)),?_⟩
  intro t
  simp only [Block.seq,← add_assoc]
  have e := (p.done t).stack (q.done (t+P.duration)) (P.good t) (Q.good _) (P.moves t)
    (Q.moves _) d g k
  rw [← units_join] at e
  exact e

def Ink.link (p : Ink P C V W a) (q : Ink Q C W U b) (d : a.combine b c need) :
    Ink (P.seq Q) C V U c := p.join q d (.refl _) (fun _ => rfl)

end
end Twin.Mist
