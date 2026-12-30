import Common
import Green

/- The two outer classes have an extra natural coordinate for explicit shifts.
The zero of the middle principal factor is implemented by a fall to b₀. -/
namespace Grid
open Layers
open scoped Classical
noncomputable section

set_option genCtorIdx false in
inductive S where
  | top : Nat → Nat → Nat → S
  | mid : Nat → Nat → S
  | bot : Nat → Nat → Nat → S

def S.ctorIdx (x : S) : Nat :=
  S.casesOn x (fun _ _ _ => 0) (fun _ _ => 1) (fun _ _ _ => 2)

open S

def encode : S → Nat
  | top i m n => code (2, code (i, code (m,n)))
  | mid i m => code (1, code (i,m))
  | bot i m n => code (0, code (i, code (m,n)))

theorem countablyInfinite : Denumerable S := by
  refine ⟨⟨encode, ?_⟩, ⟨fun n => mid n 0, ?_⟩⟩
  · intro x y e
    cases x <;> cases y <;> simp only [encode,codeInjective.eq_iff,Prod.mk.injEq] at e <;> grind
  · intro n m e
    exact (S.mid.inj e).1

def rank : S → Nat
  | top .. => 2
  | mid .. => 1
  | bot .. => 0

def base := bot 0 0 0

structure Support (P : Nat → Nat → Prop) : Prop where
  cols : ∀ j, ∃ l, P l j
  rows : ∀ l, ∃ j, P l j

def Linked (P : Nat → Nat → Prop) (a : Nat → Nat) (b : Nat → Nat → Nat) : Prop :=
  ∀ m n t, P (b m n) (a t)

def Omits (b : Nat → Nat → Nat) : Prop :=
  ∀ d : Nat, ∃ u, d < u ∧ ∀ m n, b m n ≠ u

variable {P : Nat → Nat → Prop}

def op (P : Nat → Nat → Prop) (a : Nat → Nat) (b : Nat → Nat → Nat) : S → S → S
  | bot .., bot j m n => bot j m n
  | top .., bot j m n => bot j m n
  | mid .., bot j m n => bot j m n
  | bot .., top .. => base
  | bot .., mid .. => base
  | top i _ _, top _ m n => top i m n
  | top t l n, mid j m => if P (b l n) j then mid (a t) m else base
  | mid i l, top t m n => if P l (a t) then mid i (b m n) else base
  | mid i l, mid j m => if P l j then mid i m else base

variable (a : Nat → Nat) (b : Nat → Nat → Nat)

theorem assoc (h : Linked P a b) (x y z : S) :
    op P a b (op P a b x y) z = op P a b x (op P a b y z) := by
  cases x <;> cases y <;> cases z <;>
    simp [op,base] <;> grind [Linked]

def project (a : Nat → Nat) (b : Nat → Nat → Nat) : S → S
  | top t l n => mid (a t) (b l n)
  | mid i l => mid i l
  | bot i l n => bot i l n

theorem connection (h : Linked P a b) (x y : S) :
    project a b (op P a b x y) = op P a b (project a b x) (project a b y) := by
  cases x <;> cases y <;> simp [op,project,base] <;> grind [Linked]

theorem regular (h : Support P) : Regular (op P a b) := by
  intro x
  cases x with
  | top t m n => exact ⟨top t m n, rfl⟩
  | bot i l n => exact ⟨bot i l n, rfl⟩
  | mid i l =>
    obtain ⟨j,hj⟩ := h.rows l
    obtain ⟨k,hk⟩ := h.cols i
    exact ⟨mid j k, by simp [op,hj,hk]⟩

theorem nonInverse : NonInverse (op P a b) :=
  ⟨base, base, bot 1 0 0, (by intro e; cases e), ⟨rfl,rfl⟩, ⟨rfl,rfl⟩⟩

theorem graded (h : Support P) (c : Linked P a b) : Graded (op P a b) rank := by
  refine ⟨assoc a b c, ?_, ?_⟩
  · intro x y
    cases x <;> cases y <;> simp [op,rank,base] <;> grind
  · intro x y le
    cases x with
    | bot i l n =>
      exact ⟨base, bot i l n, by cases y <;> rfl⟩
    | top t m n =>
      cases y <;> simp [rank] at le
      exact ⟨top t m n,top t m n,rfl⟩
    | mid i m =>
      cases y with
      | bot _ _ _ => simp [rank] at le
      | top t u n => exact ⟨mid i (b u n),mid (a t) m,by simp [op,c u n t]⟩
      | mid j l =>
        obtain ⟨k,hk⟩ := h.rows l
        obtain ⟨r,hr⟩ := h.cols j
        exact ⟨mid i r,mid k m,by simp [op,hr,hk]⟩

theorem sameLevel (a' : Nat → Nat) (b' : Nat → Nat → Nat) (x y : S) (e : rank x = rank y) :
    op P a b x y = op P a' b' x y := by
  cases x <;> cases y <;> first | rfl | simp [rank] at e

end
end Grid
