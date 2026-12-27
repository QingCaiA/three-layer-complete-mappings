import Joined
import MirrorSearch

namespace Bi
open Layers Lift Lift.S Compact.Transpose
open scoped Classical

variable {G : Type} [Grp G] {P : Nat → Nat → Prop} {A : Act G}
  {q : Nat → Nat → G} {I J : Nat → Prop}

def East (P : Nat → Nat → Prop) (A : Act G) :=
  Hall P A ∧ (ManyR A ∨ PlusOne P A)

def FromRight (A : Act G) (m l : Nat) :=
  ∀ n, ∃ t, n < tn t ∧ A.ran t l ∧ A.b t l = m

def GammaR (P : Nat → Nat → Prop) (A : Act G) (X : Nat → Prop) (l : Nat) :=
  Grid.Rich P l ∨ ∃ m, X m ∧ FromRight A m l

def West (P : Nat → Nat → Prop) (A : Act G) :=
  (∀ X, Bdd X → Count.FitsIn X (GammaR P A X)) ∧
  (Many A ∨ ∀ X, Bdd X → (∃ m, X m) → ∀ w, ¬ X w →
    Count.FitsIn (fun i => X i ∨ i = w) (GammaR P A X))

theorem westSwap (C : Pairing) :
    East (Compact.Transpose.flip P) (Mirror.act C A) ↔ West P A := by
  have h : ManyR (Mirror.act C A) ↔ Many A := by
    constructor
    · intro u n
      obtain ⟨t,j,b,d⟩ := u n
      exact ⟨_,b,Mirror.swapT C t,j,d,rfl⟩
    intro u n
    obtain ⟨_,b,t,j,d,rfl⟩ := u n
    refine ⟨Mirror.swapT C t,j,?_⟩
    simp only [Mirror.act,Mirror.swapSwap]
    exact ⟨b,d⟩
  simp only [East,West,Hall,PlusOne,h,Mirror.deep,Mirror.reach,Bdd]
  rfl

variable [Numbered G]

def BoxTest (P : Nat → Nat → Prop) (q : Nat → Nat → G) (A : Act G) :=
  ∃ I J, Frame P A I J ∧ ∃ U : List (Samples.Goal G), Samples.Targets I J U ∧
    Samples.check U (Samples.menus P q A U.length) = true

def Test (P : Nat → Nat → Prop) (q : Nat → Nat → G) (A : Act G) :=
  Grid.Wide P ∨ (Gaps A ∧ East P A) ∨ (Holes A ∧ West P A) ∨ BoxTest P q A

theorem eastIff (h : Grid.Support P) (c : Law P q A) (om : Gaps A) :
    Compact.Tight (prod P q A) ↔ Grid.Wide P ∨ East P A := by
  rw [horizontalIff h c om,East,strictIffPlusOne]

theorem westIff (h : Grid.Support P) (c : Law P q A) (om : Holes A) :
    Compact.Tight (prod P q A) ↔ Grid.Wide P ∨ West P A := by
  obtain ⟨C⟩ := pairing
  rw [Mirror.duality C,eastIff (supports h) (Mirror.law C c) ((Mirror.gaps C).mpr om),
    Mirror.wide,westSwap]

theorem boxIff (h : Grid.Support P) (c : Law P q A)
    (nw : ¬ Grid.Wide P) (a : ¬ Holes A) (b : ¬ Gaps A) :
    Compact.Tight (prod P q A) ↔ BoxTest P q A := by
  constructor
  · intro cm
    obtain ⟨I,J,w,_⟩ := frames h c nw a b 0
    obtain ⟨U,t,_,e⟩ := Samples.rawFinite (P := P) (q := q) (A := A) w.cs.1 w.bj
    exact ⟨I,J,w,U,t,e.mp ((windowIff h c nw w).mp cm)⟩
  rintro ⟨I,J,w,U,t,k⟩
  exact (windowIff h c nw w).mpr ((Samples.rawGiven t
    (fun x _ => Samples.valid _ _)).mpr k)

theorem boxSuffices (h : Grid.Support P) (c : Law P q A) (nw : ¬ Grid.Wide P)
    (b : BoxTest P q A) : Compact.Tight (prod P q A) := by
  obtain ⟨I,J,w,U,t,k⟩ := b
  exact (windowIff h c nw w).mpr ((Samples.rawGiven t
    (fun x _ => Samples.valid _ _)).mpr k)

theorem unified (h : Grid.Support P) (c : Law P q A) :
    Compact.Tight (prod P q A) ↔ Test P q A := by
  by_cases w : Grid.Wide P
  · exact ⟨fun _ => .inl w,fun _ => Weave.wide h c w⟩
  constructor
  · intro t
    by_cases b : Gaps A
    · exact .inr (.inl ⟨b,((eastIff h c b).mp t).resolve_left w⟩)
    by_cases a : Holes A
    · exact .inr (.inr (.inl ⟨a,((westIff h c a).mp t).resolve_left w⟩))
    exact .inr (.inr (.inr ((boxIff h c w a b).mp t)))
  rintro (u|⟨b,e⟩|⟨a,e⟩|box)
  · exact (w u).elim
  · exact (eastIff h c b).mpr (.inr e)
  · exact (westIff h c a).mpr (.inr e)
  · exact boxSuffices h c w box

end Bi
