import Design

namespace Bi
open Layers Lift

def Reserve {G : Type} [Grp G] (P : Nat → Nat → Prop) (q : Nat → Nat → G) (A : Act G) :=
  ∃ (C : Nat → Prop) (d π : Nat → Nat) (J : Nat → G → Nat → Nat) (Y : Nat → G → Nat → G),
    (∀ i, C i → Hit A i) ∧ Function.Bijective π ∧
    (∀ m, ¬ Grid.Rich P (π m) → ∀ t, A.ran t (π m) ∧ A.b t (π m) = m) ∧
    (∀ i g m, C i → ¬ (d i = m ∧ g = Grp.one) → J i g m = i ∧ Y i g m = g) ∧
    (∀ i g m, ¬ C i → Grid.Rich P (π m) → P (π m) (J i g m) ∧ Y i g m = Grp.inv (q (π m) (J i g m))) ∧
    (∀ i g k h m, (C i ∨ Grid.Rich P (π m)) → (C k ∨ Grid.Rich P (π m)) →
      J i g m = J k h m → Y i g m = Y k h m → i = k ∧ g = h) ∧
    ∀ m j y, ∃ i g, (C i ∨ Grid.Rich P (π m)) ∧ J i g m = j ∧ Y i g m = y

end Bi
