import Std

def Function.Bijective {α β : Type} (f : α → β) : Prop :=
  Function.Injective f ∧ Function.Surjective f

namespace Layers

def HasCM {S : Type} (op : S → S → S) : Prop :=
  ∃ f : S → S, Function.Bijective f ∧ Function.Bijective (fun x => op x (f x))

def Regular {S : Type} (op : S → S → S) : Prop :=
  ∀ x, ∃ y, op (op x y) x = x

def Mutual {S : Type} (op : S → S → S) (x y : S) : Prop :=
  op (op x y) x = x ∧ op (op y x) y = y

def NonInverse {S : Type} (op : S → S → S) : Prop :=
  ∃ x y z, y ≠ z ∧ Mutual op x y ∧ Mutual op x z

def Denumerable (S : Type) : Prop :=
  (∃ f : S → Nat, Function.Injective f) ∧ (∃ f : Nat → S, Function.Injective f)

def code (p : Nat × Nat) : Nat := (p.1+p.2)*(p.1+p.2) + p.1

private theorem codeLt {p q : Nat × Nat} (h : p.1+p.2 < q.1+q.2) : code p < code q := by
  have b := Nat.mul_le_mul h h
  unfold code
  rw [Nat.succ_mul, Nat.mul_succ] at b
  omega

theorem codeInjective : Function.Injective code := by
  intro p q e
  have h : p.1 + p.2 = q.1 + q.2 :=
    Nat.le_antisymm (Nat.le_of_not_lt fun u => Nat.ne_of_lt (codeLt u) e.symm)
      (Nat.le_of_not_lt fun u => Nat.ne_of_lt (codeLt u) e)
  unfold code at e
  rw [h] at e
  exact Prod.ext (by omega) (by omega)

end Layers
