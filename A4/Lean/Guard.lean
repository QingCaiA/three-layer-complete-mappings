import Weave
import MirrorPool

namespace Bi.Weave
open Layers Lift Lift.S
open scoped Classical
variable {G : Type} [Grp G]

def Need (I : Nat → Prop) (A : Act G) (i : Nat) := I i ∧ ¬ Flex A i

def Ticket (P : Nat → Nat → Prop) (A : Act G) (I : Nat → Prop) (m i : Nat) (g : G)
    (a : Option (Nat × G)) : Prop :=
  (¬ MissEnd A m ∧ a = none) ∨
  ∃ j y, I j ∧ a = some (j,y) ∧ (Grid.Deep P j ∨ ∃ w, Plenty A i j w ∧ w * y = g)

abbrev Chart (G : Type) := Nat → G → Option (Nat × G)

structure Plan (P : Nat → Nat → Prop) (A : Act G) (I : Nat → Prop)
    (m : Nat) (f : Chart G) : Prop where
  tok : ∀ i g, Need I A i → Ticket P A I m i g (f i g)
  inj : ∀ i g k w j y, Need I A i → Need I A k → f i g = some (j,y) →
    f k w = some (j,y) → i = k ∧ g = w

def Hold (I : Nat → Prop) (A : Act G) (r : Net G) (m : Nat) (f : Chart G) :=
  ∀ i g, Need I A i → ¬ O r (mid i g m) →
    (f i g = none → ¬ L r (mid i g m)) ∧
    ∀ j y, f i g = some (j,y) → ¬ R r (mid j y m)

def Ready (P : Nat → Nat → Prop) (A : Act G) (I : Nat → Prop) (r : Net G) (m : Nat) :=
  ∃ f, Plan P A I m f ∧ Hold I A r m f

end Bi.Weave
