import CapacityCount
import Routing

namespace Grid
open Layers

def Gap (b : Nat → Nat → Nat) (m : Nat) : Prop := ∀ u v, b u v ≠ m

def Key (b : Nat → Nat → Nat) (m : Nat) : Prop := Gap b m ∨ m = b 0 0

def Rich (P : Nat → Nat → Prop) (l : Nat) : Prop := ∀ n, ∃ j, n < j ∧ P l j

def Extra (P : Nat → Nat → Prop) (b : Nat → Nat → Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ m, Key b m → Rich P (f m)) ∧
    ∀ m n, Key b m → Key b n → f m = f n → m = n

def Vertical (P : Nat → Nat → Prop) (b : Nat → Nat → Nat) (E : Route.Graph) : Prop :=
  (∀ i m j l, E i m j l → P l j) ∧
  (∀ i m j l k d, E i m j l → E i m k d → j = k ∧ l = d) ∧
  (∀ i m j l a d, E i m j l → E a m j d → i = a) ∧
  (∀ i m j l t k, E i m j l → E i t k l → m = t) ∧
  (∀ i m j l t k d, E i m j l → E i t k d → ¬ Gap b m → ¬ Gap b t → m = t) ∧
  (∀ i m, Gap b m → ∃ j l, E i m j l) ∧
  (∀ j m, ∃ i l, E i m j l)

end Grid
