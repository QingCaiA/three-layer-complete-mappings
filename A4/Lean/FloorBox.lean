import Compact
import Core

namespace Bi
open Layers Lift Lift.S Window
open scoped Classical
noncomputable section

variable {G : Type} [Grp G] {P : Nat → Nat → Prop} {q : Nat → Nat → G} {A : Act G}
  {I J : Nat → Prop}

def SparseBox (P : Nat → Nat → Prop) (q : Nat → Nat → G) (A : Act G) (I J : Nat → Prop) :=
  ∃ L R : Lift.Requests G, Window.UniqueOn (fun i m => I i ∧ J m) L ∧
    Window.UniqueOn (fun i m => I i ∧ J m) R ∧
    (∀ i g m, I i → J m → prod P q A (L i g m) (R i g m) = mid i g m) ∧
    (∀ l, ¬ J l → ∀ i x j y, Window.Covers (fun i m => I i ∧ J m) L (mid i x l) →
      Window.Covers (fun i m => I i ∧ J m) L (mid j y l) → i = j ∧ x = y) ∧
    (∀ j, ¬ I j → ∀ y m z k, Window.Covers (fun i m => I i ∧ J m) R (mid j y m) →
      Window.Covers (fun i m => I i ∧ J m) R (mid j z k) → y = z ∧ m = k)

end
end Bi
