import Twin.MistSlab

namespace Twin.Mist
open Finset Capsule Row
noncomputable section

namespace Slab
variable {n C : ℕ} {s : Spec} {c z : Bool} {V W : Row (n+3)}

def Ready.either (h : Ready s c C W V) (z) :
    Ink (Plain.slab s c z W) C V V .either := by
  refine ⟨fun t => shares (Plain.set s c z W t) V,?_⟩
  intro t
  have b := h.supply t z
  refine ⟨b.screen,h.full t z,h.rows t z,?_⟩
  intro f g d
  have a : pin (Plain.set s c z W t) V f := fun i j => g.fixed ⟨i,j⟩
  apply a.close (k:=n) h.fixed
  intro r e
  rcases d with x|x
  · exact (entry _ r e).symm.trans (x r e)
  exact (exit _ r).symm.trans (x r e)

def Ready.frozen (h : Ready s c C W V) (z) (g : ∀ i,each s c ∣ V i) :
    Ink (Plain.slab s c z W) C V V .frozen := by
  refine ⟨fun t => shares (Plain.set s c z W t) V,?_⟩
  intro t
  have b := h.supply t z
  refine ⟨b.screen,h.full t z,h.rows t z,?_⟩
  intro f d
  have a : pin (Plain.set s c z W t) V f := fun i j => d.fixed ⟨i,j⟩
  exact a.zero fun i => .inl (g i)
end Slab

structure Profile (s : Spec) {n : ℕ} (C : ℕ) (V : Row (n+3)) : Prop where
  total : (∑ i,V i)=C
  low : ∀ i,s.L ≤ V i
  high : ∀ i,V i ≤ 2*s.L
  prior : ∀ i:Fin (n+3),i.val<n → V i+s.a≤2*s.L
  fixed : ∀ i:Fin (n+3),n≤i.val → s.b∣V i
  small : ∀ i,s.a∣V i

variable {n C : ℕ} {s : Spec} {V : Row (n+3)}

def Profile.little (h : Profile s C V) (z) :
    Ink (plain s (n+3) true z) C V V .frozen :=
  Slab.Ready.frozen (s:=s) (c:=true) (W:=wide _)
    ⟨h.total,h.low,h.high,fun i _ => h.small i⟩ z h.small

def Profile.large (h : Profile s C V) :
    Ink (plain s (n+3) false false) C V V .either :=
  Slab.Ready.either (s:=s) (c:=false) (W:=wide _) ⟨h.total,h.low,h.high,h.fixed⟩ _

def Profile.flushed (h : Profile s C V) (z) :
    Ink (flush s (n+3) z) C V V .frozen := (h.little z).link h.large Rule.wash

def Profile.washed (h : Profile s C V) (z) :
    ∀ d, Ink (wash s (n+3) z d) C V V .frozen
  | 0 => h.flushed z
  | d+1 => (washed h z d).link (h.flushed false) Rule.stable

end
end Twin.Mist
