import GuardLow
import StrictClosure

namespace Bi.Weave
open Layers Lift Lift.S
open scoped Classical

variable {G : Type} [Grp G] {P : Nat → Nat → Prop} {A : Act G} {I : Nat → Prop}
  {q : Nat → Nat → G} {W : T → Prop} {r : Net G} {d m : Nat} {a b z : S G}

def Slice (P : Nat → Nat → Prop) (A : Act G) (I : Nat → Prop) (r : Net G) (m : Nat) :=
  Ready P A I r m ∨ ∀ i g, I i → O r (mid i g m)

theorem member {f : Chart G} {i g j y} (p : Plan P A I m f)
    (u : Need I A i) (e : f i g = some (j,y)) : I j := by
  rcases p.tok i g u with ⟨_,h⟩|⟨k,x,t,h,_⟩
  · cases h.symm.trans e
  · cases h.symm.trans e
    exact t

theorem retain {f : Chart G} (p : Plan P A I m f) (h : Hold I A r m f)
    (sl : ∀ i g, Need I A i → ¬ O r (mid i g m) → f i g = none → mid i g m = a → mid i g m = z)
    (sr : ∀ i g j y, Need I A i → ¬ O r (mid i g m) → f i g = some (j,y) →
      mid j y m = b → mid i g m = z) :
    Slice P A I (put r a b z) m := by
  refine .inl ⟨f,p,?_⟩
  intro i g u v
  obtain ⟨w,ne⟩ := pending v
  exact ⟨fun e x => (oldL x).elim ((h i g u w).1 e) (fun t => ne (sl i g u w e t)),
    fun j y e x => (oldR x).elim ((h i g u w).2 j y e) (fun t => ne (sr i g j y u w e t))⟩

theorem stable (l : Low P A I r)
    (sl : ∀ i g, I i → mid i g m ≠ a) (sr : ∀ j y, I j → mid j y m ≠ b) :
    Slice P A I (put r a b z) m := by
  rcases l m with ⟨f,p,h⟩|o
  · exact retain p h (fun i g u _ _ e => (sl i g u.1 e).elim)
      (fun _ _ j y u _ v e => (sr j y (member p u v) e).elim)
  refine .inr ?_
  intro i g t
  obtain ⟨x,y,e⟩ := o i g t
  exact ⟨x,y,.inl e⟩

theorem highLeft {i x l} (u : I i) (v : High I d r)
    (sr : ∀ j y k, ¬ I j → mid j y k = b → mid j y k = z ∨
      (¬ L r (mid j Grp.one d) ∧ mid j Grp.one d ≠ mid i x l ∧ ∀ w t, ¬ R r (mid j w t))) :
    High I d (put r (mid i x l) b z) :=
  keepHigh v (fun _ _ _ t e => (t.1 ((mid.inj e).1.symm ▸ u)).elim) sr

theorem highRight {j y k} (u : I j) (v : High I d r)
    (sl : ∀ i g m, Injury I r i g m → mid i Grp.one d = a → mid i g m = z) :
    High I d (put r a (mid j y k) z) :=
  keepHigh v sl (fun _ _ _ t e => (t ((mid.inj e).1.symm ▸ u)).elim)

theorem fixSelf (c : Law P q A) (st : Stock A W) {i} (u : Hit A i) (n : Nat) :
    ∃ t, n < tn t ∧ W t ∧ A.dom t i ∧ A.a t i = i ∧ A.u t i = Grp.one :=
  st.left i i Grp.one (fixedAbundant c u) n

end Bi.Weave
