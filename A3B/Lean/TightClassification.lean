import DualCriterion
import Exhaust

namespace Compact
open Lift (S Grp Numbered Compat op)

variable {G : Type} [Grp G] [Numbered G] {P : Nat → Nat → Prop} {a : Nat → Nat}
  {b : Nat → Nat → Nat} {q : Nat → Nat → G} {d : Nat → Nat → Nat → G}

theorem classification (h : Grid.Support P) (c : Compat P a b q d) :
    Tight (op P a b q d) ↔ Grid.Wide P ∨ Plus P a ∨ Grid.Extra P b :=
  byHorizontal (fun h' c' e => horizontal h' c' e) h c

end Compact
