import Structure

namespace Bi
open Lift Lift.S
open scoped Classical
noncomputable section

abbrev T := Nat × Nat × Nat

def mulT (t s : T) : T := (t.1,s.2)

structure Act (G : Type) where
  dom : T → Nat → Prop
  a : T → Nat → Nat
  u : T → Nat → G
  ran : T → Nat → Prop
  b : T → Nat → Nat
  v : T → Nat → G

variable {G : Type} [Grp G]

structure Law (P : Nat → Nat → Prop) (q : Nat → Nat → G) (A : Act G) : Prop where
  ld : ∀ t s j, A.dom (mulT t s) j ↔ A.dom s j ∧ A.dom t (A.a s j)
  left : ∀ t s j, A.dom (mulT t s) j →
    A.a (mulT t s) j = A.a t (A.a s j) ∧ A.u (mulT t s) j = A.u t (A.a s j) * A.u s j
  rd : ∀ t s l, A.ran (mulT t s) l ↔ A.ran t l ∧ A.ran s (A.b t l)
  right : ∀ t s l, A.ran (mulT t s) l →
    A.b (mulT t s) l = A.b s (A.b t l) ∧ A.v (mulT t s) l = A.v t l * A.v s (A.b t l)
  link : ∀ t l j, (A.dom t j ∧ P l (A.a t j)) ↔ (A.ran t l ∧ P (A.b t l) j)
  label : ∀ t l j, A.dom t j → P l (A.a t j) → q l (A.a t j) * A.u t j = A.v t l * q (A.b t l) j

def Live (A : Act G) : Prop := ∃ t j, A.dom t j

def prod (P : Nat → Nat → Prop) (q : Nat → Nat → G) (A : Act G) : S G → S G → S G
  | bot .., bot j m n => bot j m n
  | top .., bot j m n => bot j m n
  | mid .., bot j m n => bot j m n
  | bot .., top .. => base
  | bot .., mid .. => base
  | top i _ _, top _ m n => top i m n
  | top t l n, mid j y m =>
    if A.dom (t,l,n) j then mid (A.a (t,l,n) j) (A.u (t,l,n) j * y) m else base
  | mid i x l, top t m n =>
    if A.ran (t,m,n) l then mid i (x * A.v (t,m,n) l) (A.b (t,m,n) l) else base
  | mid i x l, mid j y m => if P l j then mid i (x * q l j * y) m else base

end
end Bi
