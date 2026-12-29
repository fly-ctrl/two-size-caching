import Twin.CollarFormat

namespace Twin.Collar
open Finset Direct

open Poly Direct.Layout
variable {n : ℕ} (G : Graph n) (s : Spec) (k C t : ℕ)

def file : File :=
  ⟨raw s (trace G k).page (indices G k),C,cost G s k t⟩

def strict (s : Spec) (C : ℕ) (F : File) :=
  F.C=C ∧ restrictions s F.W ∧ Relay.placed s true F

theorem arranged : restrictions s (file G s k C t).W := by
  apply printed s (trace G k).page (indices G k)
  intro i
  obtain ⟨e,u,w⟩ := middle G k i
  have a := (trace G k).earlier u
  have b := (trace G k).earlier w
  exact (Nat.succ_le_of_lt a).trans_lt b

theorem equivalent (a : 0<n) (w : C/s.a=k+2) (g : s.b≤C) (h : C*s.cb<t) :
    strict s C (file G s k C t) ↔ G.Independent t := by
  have u : present s (line G s k) := by
    let i : Id G k := .inl (⟨0,a⟩,Clock.head k)
    exact ⟨⟨.inl i,rfl⟩,⟨.inr ((indices G k).bij i),rfl⟩⟩
  let c := labels (indices G k)
  have v := encoded_full s (Z:=cost G s k t) c (ordered G s k) u g
  have q := (Relay.record c v (ordered G s k).input_twice true).2
  rw [Relay.storage,language_code] at q
  have e : (file G s k C t).C=C := rfl
  rw [strict,and_iff_right e,and_iff_right (arranged G s k C t)]
  exact q.symm.trans (graph G s k C t a w g h)

end Twin.Collar
