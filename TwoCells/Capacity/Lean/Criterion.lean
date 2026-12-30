import Structure
import Necessity
import Horizontal
import FinishTags
import Infinite

namespace Lift
open Layers S
open scoped Classical

variable {G : Type} [Grp G] {P : Nat → Nat → Prop}
  {a : Nat → Nat} {b : Nat → Nat → Nat} {q : Nat → Nat → G} {d : Nat → Nat → Nat → G}

theorem classification [Numbered G] (h : Grid.Support P) (c : Compat P a b q d) :
    HasCM (op P a b q d) ↔ Grid.Wide P ∨ Grid.Fits P a ∨ Grid.Extra P b := by
  constructor
  · exact necessary c.linked
  · rintro (w|f|e)
    · exact horizontal h c (.inl w)
    · exact horizontal h c (Grid.capacityIff.mpr (.inr f))
    · by_cases w : Grid.Wide P
      · exact horizontal h c (.inl w)
      exact vertical h c (Grid.fewGaps w e) e

theorem finiteReduction [Numbered G] (h : Grid.Support P) (c : Compat P a b q d) :
    HasCM (op P a b q d) ↔ HasCM (Grid.op P a b) :=
  (classification h c).trans (Grid.classification h c.linked).symm

theorem unrestricted (h : Grid.Support P) (cnt : Denumerable G) :
    HasCM (op P a b q d) := by
  obtain ⟨f,t,u,_⟩ := unlimited (a := a) (b := b) (q := q) (d := d) h cnt
  exact ⟨f,t,u⟩

noncomputable def crossOp (k m : Nat) (q : Nat → Nat → G) :=
  op (Grid.Cross k) (Grid.shift m) Grid.fixed q (canonical (Grid.shift m) Grid.fixed q)

noncomputable def dualOp (k m : Nat) (q : Nat → Nat → G) :=
  op (Grid.dual k) Grid.constant (Grid.tailMap m) q (canonical Grid.constant (Grid.tailMap m) q)

theorem thresholds [Numbered G] (k m : Nat) (hk : 0 < k) (q : Nat → Nat → G) :
    (HasCM (crossOp k m q) ↔ m ≤ k) ∧ (HasCM (dualOp k m q) ↔ m+1 ≤ k) :=
  ⟨(finiteReduction (Grid.crossSupport hk) (crossCompat k m q)).trans
    (Grid.horizontalThreshold hk m),
   (finiteReduction (Grid.dualSupport hk) (dualCompat k m q)).trans
    (Grid.verticalThreshold hk m)⟩

structure SameData {X : Type} (p s : X → X → X) (rank : X → Nat) : Prop where
  inside : ∀ x y, rank x = rank y → p x y = s x y
  ideals : ideal p = ideal s
  order : ∀ x y, (JLe p x y ↔ rank x ≤ rank y) ∧ (JLe s x y ↔ rank x ≤ rank y)
  green : R p = R s ∧ L p = L s ∧ H p = H s ∧ D p = D s
  factors : ∀ x, HEq (factorOp (ideal p) p x) (factorOp (ideal s) s x)

theorem sameGrid {a' b' d'} (h : Grid.Support P) (c : Compat P a b q d)
    (c' : Compat P a' b' q d') : SameData (op P a b q d) (op P a' b' q d') rank := by
  have g := graded h c
  have k := graded h c'
  have w := sameLevel (P := P) (q := q) a b d a' b' d'
  have z := sameCellsOfEqual w
  exact ⟨w,idealsAgree g k,fun x y => ⟨jLeIff g x y,jLeIff k x y⟩,
    greenAgree g k (unitsOfRegular g (regular a b q d h))
      (unitsOfRegular k (regular a' b' q d' h)) z,factorsAgree g k z⟩

theorem sharpTwins [Numbered G] (k : Nat) (hk : 0 < k) (q : Nat → Nat → G) :
    SameData (crossOp k k q) (crossOp k (k+1) q) rank ∧
    HasCM (crossOp k k q) ∧ ¬ HasCM (crossOp k (k+1) q) :=
  ⟨sameGrid (Grid.crossSupport hk) (crossCompat k k q) (crossCompat k (k+1) q),
    (thresholds k k hk q).1.mpr (Nat.le_refl _),
    fun t => Nat.not_succ_le_self _ ((thresholds k (k+1) hk q).1.mp t)⟩

theorem dualTwins [Numbered G] (k : Nat) (hk : 0 < k) (q : Nat → Nat → G) :
    SameData (dualOp k (k-1) q) (dualOp k k q) rank ∧
    HasCM (dualOp k (k-1) q) ∧ ¬ HasCM (dualOp k k q) :=
  ⟨sameGrid (Grid.dualSupport hk) (dualCompat k (k-1) q) (dualCompat k k q),
    (thresholds k (k-1) hk q).2.mpr (by omega),
    fun t => Nat.not_succ_le_self _ ((thresholds k k hk q).2.mp t)⟩

theorem imageBand (k m : Nat) (q : Nat → Nat → G) :
    ∃ e : Nat → S G, Function.Injective e ∧
    (∀ t u, crossOp k m q (e t) (e u) = e t) ∧
    (∀ t i j, project (Grid.shift m) Grid.fixed (canonical (Grid.shift m) Grid.fixed q)
      (top t i j) = e t) := by
  let d := canonical (Grid.shift m) Grid.fixed q
  let e := fun t => mid (Grid.shift m t) (d t 0 0) 0
  refine ⟨e,fun {t u} z => Nat.add_right_cancel (mid.inj z).1,?_,fun _ _ _ => rfl⟩
  intro t u
  exact ((connectionIff.mpr (crossCompat k m q)) (top t 0 0) (top u 0 0)).symm

theorem classesInfinite (h : Grid.Support P) (c : Compat P a b q d) (x : S G) :
    ∃ u : Nat → S G, Function.Injective u ∧
      ∀ n, D (op P a b q d) x (u n) ∧ J (op P a b q d) x (u n) := by
  have lift (u : Nat → S G) (inj : Function.Injective u)
      (e : ∀ n, rank x = rank (u n)) :
      Function.Injective u ∧ ∀ n, D (op P a b q d) x (u n) ∧ J (op P a b q d) x (u n) :=
    ⟨inj,fun n => ⟨((coordinates h c).block _ _).mpr (e n),
      (jIff (graded h c) _ _).mpr (e n)⟩⟩
  cases x with
  | top _ _ _ => exact ⟨_,lift (fun k => top k 0 0) (fun {_ _} e => (top.inj e).1) (fun _ => rfl)⟩
  | mid _ g _ => exact ⟨_,lift (fun k => mid k g 0) (fun {_ _} e => (mid.inj e).1) (fun _ => rfl)⟩
  | bot _ _ _ => exact ⟨_,lift (fun k => bot k 0 0) (fun {_ _} e => (bot.inj e).1) (fun _ => rfl)⟩

end Lift
