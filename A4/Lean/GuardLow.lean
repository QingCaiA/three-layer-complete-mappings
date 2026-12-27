import Guard
import StrictHigh
namespace Bi.Weave
open Layers Lift Lift.S
variable {G : Type} [Grp G]

def Low (P : Nat → Nat → Prop) (A : Act G) (I : Nat → Prop) (r : Net G) :=
  ∀ m, Ready P A I r m ∨ ∀ i g, I i → O r (mid i g m)

def Mend (P : Nat → Nat → Prop) (A : Act G) (I : Nat → Prop) :=
  ∃ b, ∀ m, b < m → ∀ (k : Nat) (x : G), ∃ f, Plan P A I m f ∧
    (Need I A k → f k x ≠ none)

def Valid (P : Nat → Nat → Prop) (A : Act G) (I : Nat → Prop) (d : Nat) (r : Net G) :=
  Low P A I r ∧ High I d r

end Bi.Weave
