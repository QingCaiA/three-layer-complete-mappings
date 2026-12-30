import Design

namespace Bi.Window
open Layers Lift Lift.S

def Common {G : Type} (A : Act G) : Prop :=
  ∀ t s, A.dom t = A.dom s ∧ A.a t = A.a s ∧ A.u t = A.u s ∧
    A.ran t = A.ran s ∧ A.b t = A.b s ∧ A.v t = A.v s

variable {G : Type} [Grp G]

structure Tail (P : Nat → Nat → Prop) (A : Act G) (n : Nat) : Prop where
  left : ∀ t j, n < j → A.dom t j ∧ A.a t j = j ∧ A.u t j = Grp.one
  right : ∀ t l, n < l → A.ran t l ∧ A.b t l = l ∧ A.v t l = Grp.one
  near : ∀ l j, n < l → P l j → j ≤ n ∧ Grid.Deep P j
  far : ∀ l j, n < j → P l j → l ≤ n ∧ Grid.Rich P l

def box (n i m : Nat) := i ≤ n ∧ m ≤ n
def strip (n i _m : Nat) := i ≤ n

def key [Numbered G] (i : Nat) (g : G) (m : Nat) := code (i,code (tag g,m))

omit [Grp G] in
theorem keyInj [Numbered G] {i g m j h k} (e : key (G := G) i g m = key j h k) :
    i = j ∧ g = h ∧ m = k := by
  simpa only [key,codeInjective.eq_iff,Prod.mk.injEq,tagInj.eq_iff] using e

def Ltop [Numbered G] (i : Nat) (g : G) (m : Nat) : S G := top 0 (key i g m) 0
def Rtop [Numbered G] (i : Nat) (g : G) (m : Nat) : S G := top (2*key i g m) 0 0

def UniqueOn (X : Nat → Nat → Prop) (L : Requests G) : Prop :=
  ∀ ⦃i g m j h k⦄, X i m → X j k → L i g m = L j h k → i = j ∧ g = h ∧ m = k

structure Stage [Numbered G] (P : Nat → Nat → Prop) (q : Nat → Nat → G) (A : Act G)
    (X : Nat → Nat → Prop) (L R : Requests G) : Prop where
  li : UniqueOn X L
  ri : UniqueOn X R
  ls : ∀ i g m, X i m → L i g m = Ltop i g m ∨ ∃ x l, L i g m = mid i x l
  rs : ∀ i g m, X i m → R i g m = Rtop i g m ∨ ∃ j y, R i g m = mid j y m
  eq : ∀ i g m, X i m → prod P q A (L i g m) (R i g m) = mid i g m

def Covers (X : Nat → Nat → Prop) (L : Requests G) (x : S G) := ∃ i g m, X i m ∧ L i g m = x

def ThinL (n : Nat) (L : Requests G) :=
  ∀ l, n < l → ∀ i x j y, Covers (box n) L (mid i x l) →
    Covers (box n) L (mid j y l) → i = j ∧ x = y

def ThinR (n : Nat) (X : Nat → Nat → Prop) (R : Requests G) :=
  ∀ j, n < j → ∀ y m z k, Covers X R (mid j y m) →
    Covers X R (mid j z k) → y = z ∧ m = k

def BoundedR (X : Nat → Nat → Prop) (R : Requests G) :=
  ∃ r, ∀ j y m, Covers X R (mid j y m) → j ≤ r

def Certificate [Numbered G] (P : Nat → Nat → Prop) (q : Nat → Nat → G) (A : Act G)
    (n : Nat) : Prop :=
  ∃ L R, Stage P q A (box n) L R ∧ ThinL n L ∧ ThinR n (box n) R

end Bi.Window
