import Criterion

namespace Compact
open Layers Lift

def Tight {G : Type} (p : S G → S G → S G) : Prop :=
  ∃ f : S G → S G, Function.Bijective f ∧ Function.Bijective (fun x => p x (f x)) ∧
    ∀ i m n, f (S.bot i m n) = S.bot i m n

def Plus (P : Nat → Nat → Prop) (a : Nat → Nat) : Prop :=
  ∃ u : Nat → Nat, (∀ i, (Grid.Miss a i ∨ i = a 0) → Grid.Deep P (u i)) ∧
    ∀ i j, (Grid.Miss a i ∨ i = a 0) → (Grid.Miss a j ∨ j = a 0) → u i = u j → i = j

end Compact
