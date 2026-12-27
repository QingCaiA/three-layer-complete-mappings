import Classification
import Coordinates
import FiniteIff
import Rect

/-!
Problem 15.2. Three independent model families.  The existential variable
in each conclusion controls both permutations on the entire carrier.
-/

namespace Research
open Layers

structure SameData {S : Type} (p q : S → S → S) (rank : S → Nat) : Prop where
  inside : ∀ x y, rank x = rank y → p x y = q x y
  ideals : ideal p = ideal q
  order : ∀ x y, (JLe p x y ↔ rank x ≤ rank y) ∧ (JLe q x y ↔ rank x ≤ rank y)
  green : R p = R q ∧ L p = L q ∧ H p = H q ∧ D p = D q
  factors : ∀ x, HEq (factorOp (ideal p) p x) (factorOp (ideal q) q x)

theorem sameData {S : Type} {p q : S → S → S} {rank : S → Nat}
    (g : Graded p rank) (k : Graded q rank) (r : Regular p) (s : Regular q)
    (w : ∀ x y, rank x = rank y → p x y = q x y) :
    SameData p q rank := by
  have h := sameCellsOfEqual w
  exact ⟨w, idealsAgree g k, fun x y => ⟨jLeIff g x y,jLeIff k x y⟩,
    greenAgree g k (unitsOfRegular g r) (unitsOfRegular k s) h,factorsAgree g k h⟩

theorem rectangular :
    (¬ HasCM Rect.midOp) ∧
    ∀ σ : Fin 4 → Fin 3, Denumerable Rect.S ∧ Graded (Rect.op σ) Rect.rank ∧
      Regular (Rect.op σ) ∧ NonInverse (Rect.op σ) ∧
      ∃ f : Rect.S → Rect.S, Function.Bijective f ∧
        Function.Bijective (fun x => Rect.op σ x (f x)) :=
  ⟨Rect.noMiddle,fun σ => ⟨Rect.denumerable,Rect.graded σ,Rect.regular σ,
    Rect.nonInverse σ,Rect.positive σ⟩⟩

theorem finiteMiddle (σ : Fin 4 → Fin 4) :
    Denumerable Small.S ∧ Graded (Small.op σ) Small.rank ∧
    Regular (Small.op σ) ∧ NonInverse (Small.op σ) ∧
    Lines (Small.op σ) Small.rank Small.row Small.col ∧
    ((∃ f : Small.S → Small.S, Function.Bijective f ∧
       Function.Bijective (fun x => Small.op σ x (f x))) ↔ ∃ s t, σ s ≠ σ t) :=
  ⟨Small.denumerable,Small.graded σ,Small.regular σ,Small.nonInverse σ,
    Small.coordinates σ,Small.finiteIff σ⟩

theorem finiteTwins :
    SameData (Small.op id) (Small.op Small.bad) Small.rank ∧
      HasCM (Small.op id) ∧ ¬ HasCM (Small.op Small.bad) :=
  ⟨sameData (Small.graded _) (Small.graded _) (Small.regular _) (Small.regular _)
    (Small.within _ _),Small.positive,Small.negative⟩

open Grid

theorem classesInfinite (P : Nat → Nat → Prop) (a : Nat → Nat)
    (b : Nat → Nat → Nat) (h : Support P) (c : Linked P a b) (x : Grid.S) :
    ∃ u : Nat → Grid.S, Function.Injective u ∧
      ∀ n, D (op P a b) x (u n) ∧ J (op P a b) x (u n) := by
  have lift (u : Nat → Grid.S) (inj : Function.Injective u)
      (e : ∀ n, rank x = rank (u n)) :
      Function.Injective u ∧ ∀ n, D (op P a b) x (u n) ∧ J (op P a b) x (u n) :=
    ⟨inj,fun n => ⟨((coordinates a b h c).block _ _).mpr (e n),
      (jIff (graded a b h c) _ _).mpr (e n)⟩⟩
  cases x with
  | top t m n => exact ⟨_,lift (fun k => S.top k 0 0) (fun {_ _} e => (S.top.inj e).1) (fun _ => rfl)⟩
  | mid i m => exact ⟨_,lift (fun k => S.mid k 0) (fun {_ _} e => (S.mid.inj e).1) (fun _ => rfl)⟩
  | bot i l n => exact ⟨_,lift (fun k => S.bot k 0 0) (fun {_ _} e => (S.bot.inj e).1) (fun _ => rfl)⟩

/-- Independent expanded statement of the countable three-class result. -/
theorem problem15_2_subclass (P : Nat → Nat → Prop) (a : Nat → Nat) (b : Nat → Nat → Nat)
    (rows : ∀ l, ∃ j, P l j) (cols : ∀ j, ∃ l, P l j)
    (c : ∀ m n t, P (b m n) (a t)) :
    Denumerable Grid.S ∧ Regular (op P a b) ∧ NonInverse (op P a b) ∧
    (∀ x y z, op P a b (op P a b x y) z = op P a b x (op P a b y z)) ∧
    Lines (op P a b) rank row col ∧
    ((∃ f : Grid.S → Grid.S, Function.Bijective f ∧
        Function.Bijective (fun x => op P a b x (f x))) ↔
      (∀ n, ∃ l j, n < l ∧ n < j ∧ P l j) ∨
      (∃ u : Nat → Nat, (∀ i, (¬ ∃ t, a t = i) → ∀ n, ∃ l, n < l ∧ P l (u i)) ∧
        ∀ i j, (¬ ∃ t, a t = i) → (¬ ∃ t, a t = j) → u i = u j → i = j) ∨
      (∃ v : Nat → Nat, (∀ m, ((∀ s t, b s t ≠ m) ∨ m = b 0 0) →
        ∀ n, ∃ j, n < j ∧ P (v m) j) ∧
        ∀ m n, ((∀ s t, b s t ≠ m) ∨ m = b 0 0) →
          ((∀ s t, b s t ≠ n) ∨ n = b 0 0) → v m = v n → m = n)) := by
  have h : Support P := ⟨cols,rows⟩
  exact ⟨countablyInfinite,regular a b h,nonInverse a b,assoc a b c,
    coordinates a b h c,classification h c⟩

theorem sameGrid {P : Nat → Nat → Prop} {a a' : Nat → Nat} {b b' : Nat → Nat → Nat}
    (h : Support P) (c : Linked P a b) (c' : Linked P a' b') :
    SameData (op P a b) (op P a' b') rank :=
  sameData (graded a b h c) (graded a' b' h c') (regular a b h)
    (regular a' b' h) (sameLevel a b a' b')

theorem crossTwins :
    SameData (op (Cross 1) id fixed) (op (Cross 1) constant fixed) rank ∧
    HasCM (op (Cross 1) id fixed) ∧ ¬ HasCM (op (Cross 1) constant fixed) := by
  have h := crossSupport (k := 1) (by decide +kernel)
  have c (a) : Linked (Cross 1) a fixed := fun _ _ _ => .inl rfl
  exact ⟨sameGrid h (c id) (c constant),(criterion h (c id) fixedOmits).mpr crossId,
    fun t => crossZero ((criterion h (c constant) fixedOmits).mp t)⟩

/-- Even the two projected images may be isomorphic countably infinite
left zero bands. Their positions inside the middle block matter. -/
theorem sharpTwins (k : Nat) (hk : 0 < k) :
    SameData (op (Cross k) (shift k) fixed) (op (Cross k) (shift (k+1)) fixed) rank ∧
    HasCM (op (Cross k) (shift k) fixed) ∧
    ¬ HasCM (op (Cross k) (shift (k+1)) fixed) := by
  have c (m) : Linked (Cross k) (shift m) fixed := fun _ _ _ => .inl rfl
  exact ⟨sameGrid (crossSupport hk) (c k) (c (k+1)),
    (horizontalThreshold hk k).mpr (Nat.le_refl _),
    fun t => Nat.not_succ_le_self _ ((horizontalThreshold hk (k+1)).mp t)⟩

theorem imageBand (k m : Nat) :
    Function.Injective (fun t => S.mid (shift m t) 0) ∧
    (∀ t u, op (Cross k) (shift m) fixed (S.mid (shift m t) 0) (S.mid (shift m u) 0) =
      S.mid (shift m t) 0) ∧
    (∀ t i j, project (shift m) fixed (S.top t i j) = S.mid (shift m t) 0) := by
  refine ⟨fun {t u} e => Nat.add_right_cancel (S.mid.inj e).1,?_,fun _ _ _ => rfl⟩
  intro t u
  simp [op,Cross]

theorem twoThresholds (k m : Nat) (hk : 0 < k) :
    (HasCM (op (Cross k) (shift m) fixed) ↔ m ≤ k) ∧
    (HasCM (op (dual k) constant (tailMap m)) ↔ m + 1 ≤ k) :=
  ⟨horizontalThreshold hk m,verticalThreshold hk m⟩

end Research
