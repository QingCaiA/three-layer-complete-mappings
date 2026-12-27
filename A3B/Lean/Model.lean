import Classification

namespace Lift
open Layers
open scoped Classical
noncomputable section

class Grp (G : Type) extends Mul G where
  one : G
  inv : G → G
  assoc : ∀ x y z : G, x * y * z = x * (y * z)
  one_mul : ∀ x : G, one * x = x
  mul_one : ∀ x : G, x * one = x
  inv_mul : ∀ x : G, inv x * x = one
  mul_inv : ∀ x : G, x * inv x = one

class Numbered (G : Type) where
  size : Nat
  index : G → Fin size
  bij : Function.Bijective index

variable {G : Type}

def tag [Numbered G] (g : G) : Nat := (Numbered.index g).val

theorem tagInj [Numbered G] : Function.Injective (tag (G := G)) :=
  fun {_ _} h => Numbered.bij.1 (Fin.ext h)

theorem tagLt [Numbered G] (g : G) : tag g < Numbered.size G := (Numbered.index g).isLt

set_option genCtorIdx false in
inductive S (G : Type) where
  | top : Nat → Nat → Nat → S G
  | mid : Nat → G → Nat → S G
  | bot : Nat → Nat → Nat → S G

def S.ctorIdx (x : S G) : Nat :=
  S.casesOn x (fun _ _ _ => 0) (fun _ _ _ => 1) (fun _ _ _ => 2)

open S

def rank : S G → Nat
  | top .. => 2
  | mid .. => 1
  | bot .. => 0

def base : S G := bot 0 0 0

def project (a : Nat → Nat) (b : Nat → Nat → Nat) (d : Nat → Nat → Nat → G) : S G → S G
  | top t m n => mid (a t) (d t m n) (b m n)
  | mid i g l => mid i g l
  | bot i m n => bot i m n

variable [Grp G]

structure Compat (P : Nat → Nat → Prop) (a : Nat → Nat) (b : Nat → Nat → Nat)
    (q : Nat → Nat → G) (d : Nat → Nat → Nat → G) : Prop where
  linked : Grid.Linked P a b
  rect : ∀ t m n s u v, d t m n * q (b m n) (a s) * d s u v = d t u v

def op (P : Nat → Nat → Prop) (a : Nat → Nat) (b : Nat → Nat → Nat)
    (q : Nat → Nat → G) (d : Nat → Nat → Nat → G) : S G → S G → S G
  | bot .., bot j m n => bot j m n
  | top .., bot j m n => bot j m n
  | mid .., bot j m n => bot j m n
  | bot .., top .. => base
  | bot .., mid .. => base
  | top i _ _, top _ m n => top i m n
  | top t l n, mid j y m =>
    if P (b l n) j then mid (a t) (d t l n * q (b l n) j * y) m else base
  | mid i x l, top t m n =>
    if P l (a t) then mid i (x * q l (a t) * d t m n) (b m n) else base
  | mid i x l, mid j y m => if P l j then mid i (x * q l j * y) m else base

abbrev TGraph (G : Type) := Nat → G → Nat → Nat → G → Nat → G → Prop

structure TVertical (P : Nat → Nat → Prop) (b : Nat → Nat → Nat)
    (q : Nat → Nat → G) (E : TGraph G) : Prop where
  ok : ∀ ⦃i g m j y l x⦄, E i g m j y l x → P l j ∧ x * q l j * y = g
  row : ∀ ⦃i g m j y l x k z r w⦄, E i g m j y l x → E i g m k z r w →
    j = k ∧ y = z ∧ l = r ∧ x = w
  col : ∀ ⦃i g m j y l x a h r w⦄, E i g m j y l x → E a h m j y r w → i = a ∧ g = h
  lab : ∀ ⦃i g m j y l x h n k z⦄, E i g m j y l x → E i h n k z l x → g = h ∧ m = n
  rare : ∀ ⦃i g m j y l x h n k z r w⦄, E i g m j y l x → E i h n k z r w →
    ¬ Grid.Gap b m → ¬ Grid.Gap b n → g = h ∧ m = n
  gap : ∀ i g m, Grid.Gap b m → ∃ j y l x, E i g m j y l x
  allCol : ∀ j y m, ∃ i g l x, E i g m j y l x

end
end Lift
