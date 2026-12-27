import Tests
import FloorLoose
import ParentA

namespace Bi
open Layers Lift Lift.S Compact.Transpose
open scoped Classical

variable {G : Type} [Grp G] {P : Nat → Nat → Prop} {A : Act G}
  {q : Nat → Nat → G} {I J : Nat → Prop}

variable [Numbered G]

theorem rematch (h : Grid.Support P) (c : Law P q A) (many : ManyR A) :
    Compact.Tight (prod P q A) ↔ HasCM (prod P q A) := by
  refine ⟨forget,fun cm => ?_⟩
  by_cases nw : Grid.Wide P
  · exact Weave.wide h c nw
  by_cases b : Gaps A
  · exact withoutGaps h c nw (hallNecessary c nw b cm) (.inl many)
  by_cases a : Holes A
  · obtain ⟨C⟩ := pairing
    have om := (Mirror.gaps C).mpr a
    have w := fun e => nw (Mirror.wide.mp e)
    obtain ⟨hall,extra⟩ := looseNecessary (Mirror.law C c) w om (mirrorLoose C cm)
    exact (Mirror.duality C).mpr (withoutGaps (supports h) (Mirror.law C c) w hall
      (Classical.or_iff_not_imp_left.mpr extra))
  exact (cofinite h c a b).mpr cm

theorem infiniteIff (h : Grid.Support P) (c : Law P q A) :
    HasCM (prod P q A) ↔ Test P q A ∨ Hall P A := by
  constructor
  · intro cm
    by_cases w : Grid.Wide P
    · exact .inl (.inl w)
    by_cases z : ManyR A
    · exact .inl ((unified h c).mp ((rematch h c z).mpr cm))
    exact .inr (hallNecessary c w (fewGaps z) cm)
  rintro (u|hall)
  · exact forget ((unified h c).mpr u)
  exact Bi.horizontal h c (.inr hall)

theorem exactLoss (h : Grid.Support P) (c : Law P q A) :
    (HasCM (prod P q A) ∧ ¬ Compact.Tight (prod P q A)) ↔
      ¬ Grid.Wide P ∧ ¬ ManyR A ∧ Hall P A ∧ ¬ PlusOne P A := by
  constructor
  · rintro ⟨cm,bad⟩
    have w : ¬ Grid.Wide P := fun e => bad (Weave.wide h c e)
    have z : ¬ ManyR A := fun e => bad ((rematch h c e).mpr cm)
    have hall := hallNecessary c w (fewGaps z) cm
    exact ⟨w,z,hall,fun p => bad (withoutGaps h c w hall (.inr (strictIffPlusOne.mpr p)))⟩
  rintro ⟨w,z,hall,e⟩
  exact ⟨Bi.horizontal h c (.inr hall),fun cm =>
    e (strictIffPlusOne.mp (strictNecessary c w z cm))⟩

theorem eastCore (h : Grid.Support P) (c : Law P q A) (om : Gaps A) (nw : ¬ Grid.Wide P)
    {d} (deep : Grid.Deep P d) :
    Compact.Tight (prod P q A) ↔ Bdd (fun i => ¬ Hit A i) ∧
      CoreMatch P A ∧ (ManyR A ∨ CoreAvoid P A d) := by
  rw [horizontalIff h c om,or_iff_right nw,strictByCore c nw deep]
  constructor
  · rintro ⟨hall,m⟩
    obtain ⟨b,k⟩ := reduceHall nw hall
    exact ⟨b,k,m.imp id And.right⟩
  rintro ⟨b,k,m⟩
  exact ⟨hallNecessary c nw om (viaCore h c nw b k),m.imp id (fun s => ⟨b,s⟩)⟩

theorem menu (h : Grid.Support P) (c : Law P q A)
    (u : Window.Common A) {n} (tail : Window.Tail P A n) :
    Compact.Tight (prod P q A) ↔ Window.Compact P q A n := by
  have a : ¬ Holes A := by
    intro k
    obtain ⟨i,e,v⟩ := k n
    obtain ⟨d,b,_⟩ := tail.left (0,0,0) i e
    exact v ⟨_,_,d,b⟩
  have b : ¬ Gaps A := by
    intro k
    obtain ⟨m,e,v⟩ := k n
    obtain ⟨d,b,_⟩ := tail.right (0,0,0) m e
    exact v _ _ d b
  exact (cofinite h c a b).trans (Research.finiteMenu h u tail)

end Bi
