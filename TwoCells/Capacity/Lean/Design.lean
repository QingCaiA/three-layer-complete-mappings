import Orbit
import Supply
namespace Bi
open Layers Lift Lift.S

def Plenty {G : Type} (A : Act G) (i j : Nat) (w : G) : Prop :=
  Unbd tn (fun t => A.dom t j ∧ A.a t j = i ∧ A.u t j = w)

def Design {G : Type} [Grp G] (P : Nat → Nat → Prop) (A : Act G) : Prop :=
  ∃ (π l : Nat → Nat → Nat) (a b : Nat → G) (use : Nat → Nat → Prop),
    (∀ k, Function.Bijective (π k)) ∧
    (∀ i k, use i k → P (l i k) (π k i)) ∧
    (∀ i k d, use i k → use i d → l i k = l i d → k = d) ∧
    (∀ i k, ¬ use i k → ∃ w, Plenty A i (π k i) w ∧ w * b (π k i) = a i)

end Bi
