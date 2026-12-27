import Loss
import Examples

namespace Compact
open Layers F
open Lift (Grp Numbered Compat canonical SameData)
open scoped Classical
noncomputable section

variable {G B : Type} [Grp G] {P : Nat → Nat → Prop} {a : Nat → Nat}
  {b : Nat → Nat → Nat} {q : Nat → Nat → G} {d : Nat → Nat → Nat → G}
  (o : B)

theorem finite [Numbered G] [Numbered B] (h : Grid.Support P) (c : Compat P a b q d) :
    HasCM (mul o P a b q d) ↔ Grid.Wide P ∨ Plus P a ∨ Grid.Extra P b :=
  (bridge o).trans (classification h c)

theorem middleSpent [Numbered B] {f : F G B → F G B}
    (hf : Function.Bijective f) (hp : Function.Bijective (fun x => mul o P a b q d x (f x))) :
    (∀ i x l, ∃ g m, mul o P a b q d (mid i x l) (f (mid i x l)) = mid i g m) ∧
    (∀ j y m, ∃ X i g, f X = mid j y m ∧ mul o P a b q d X (f X) = mid i g m) := by
  obtain ⟨u,v⟩ := conserve o hf hp.1
  constructor
  · intro i x l
    have n : ¬ low (mul o P a b q d (mid i x l) (f (mid i x l))) :=
      fun t => (by cases (v _).mp t)
    cases e : f (mid i x l) <;> rw [e] at n <;>
      simp [mul,low,rank] at n ⊢ <;> grind
  · intro j y m
    obtain ⟨X,e⟩ := hf.2 (mid j y m)
    have n : ¬ low (mul o P a b q d X (f X)) := by
      intro t
      have := (u X).mpr ((v X).mp t)
      rw [e] at this
      cases this
    refine ⟨X,?_⟩
    rw [e] at n ⊢
    cases X <;> simp [mul,low,rank] at n ⊢ <;> grind

theorem wideFixed (h : Grid.Support P) (c : Compat P a b q d) (w : Grid.Wide P)
    (cnt : ∃ num : G → Nat, Function.Injective num) :
    ∃ k : F G B → F G B, Function.Bijective k ∧
      Function.Bijective (fun x => mul o P a b q d x (k x)) ∧
      (∀ i m n, k (.top i m n) = .top i m n) ∧ ∀ r, k (.bot r) = .bot r := by
  obtain ⟨f,hf,hg,v,u⟩ := exhaust (q := q) (d := d) cnt h c.linked (.inl w)
  obtain ⟨k,r,s,t,z⟩ := transfer o hf hg v
  exact ⟨k,r,s,fun i m n => t i m n (u w i m n),z⟩

def cross (k m : Nat) (q : Nat → Nat → G) :=
  mul o (Grid.Cross k) (Grid.shift m) Grid.fixed q (canonical (Grid.shift m) Grid.fixed q)

def dual (k m : Nat) (q : Nat → Nat → G) :=
  mul o (Grid.dual k) Grid.constant (Grid.tailMap m) q (canonical Grid.constant (Grid.tailMap m) q)

variable [Numbered B] [Numbered G]

theorem thresholds (k m : Nat) (hk : 0 < k) (q : Nat → Nat → G) :
    (HasCM (cross o k m q) ↔ m+1 ≤ k) ∧ (HasCM (dual o k m q) ↔ m+1 ≤ k) :=
  ⟨(finite o (Grid.crossSupport hk) (Lift.crossCompat k m q)).trans (crossCondition k m),
   (finite o (Grid.dualSupport hk) (Lift.dualCompat k m q)).trans (dualCondition k m)⟩

theorem twins (k : Nat) (hk : 0 < k) (q : Nat → Nat → G) :
    SameData (cross o k (k-1) q) (cross o k k q) rank ∧
    SameData (dual o k (k-1) q) (dual o k k q) rank ∧
    HasCM (cross o k (k-1) q) ∧ ¬ HasCM (cross o k k q) ∧
    HasCM (dual o k (k-1) q) ∧ ¬ HasCM (dual o k k q) ∧ HasCM (Lift.crossOp k k q) :=
  ⟨sameGrid o (Grid.crossSupport hk) (Lift.crossCompat k _ q) (Lift.crossCompat k _ q),
   sameGrid o (Grid.dualSupport hk) (Lift.dualCompat k _ q) (Lift.dualCompat k _ q),
   (thresholds o k _ hk q).1.mpr (by omega),
   fun t => Nat.not_succ_le_self _ ((thresholds o k k hk q).1.mp t),
   (thresholds o k _ hk q).2.mpr (by omega),
   fun t => Nat.not_succ_le_self _ ((thresholds o k k hk q).2.mp t),
   (Lift.thresholds k k hk q).1.mpr (Nat.le_refl _)⟩

omit [Numbered B] [Numbered G] in
theorem imageBand (k m : Nat) (q : Nat → Nat → G) :
    ∃ e : Nat → F G B, Function.Injective e ∧
    (∀ t u, cross o k m q (e t) (e u) = e t) ∧
    (∀ t i j, project (Grid.shift m) Grid.fixed (canonical (Grid.shift m) Grid.fixed q)
      (top t i j) = e t) := by
  let d := canonical (Grid.shift m) Grid.fixed q
  let e := fun t => mid (B := B) (Grid.shift m t) (d t 0 0) 0
  refine ⟨e,fun {t u} z => Nat.add_right_cancel (mid.inj z).1,?_,fun _ _ _ => rfl⟩
  intro t u
  exact (((connectionIff o).mpr (Lift.crossCompat k m q)) (top t 0 0) (top u 0 0)).symm

end
end Compact
