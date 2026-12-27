import ParentB
import Comparison
import FloorFactors
import StrictCross

namespace Research
open Bi Lift Layers

variable {G B : Type} [Grp G] [Numbered G] {P : Nat → Nat → Prop}
  {q : Nat → Nat → G} {A : Act G}

theorem unifiedZero (h : Grid.Support P) (c : Law P q A) :
    (∀ x, Floor.mul () P q A x (.bot ()) = .bot () ∧ Floor.mul () P q A (.bot ()) x = .bot ()) ∧
    ((∃ f : Compact.F G Unit → Compact.F G Unit, Function.Bijective f ∧
      Function.Bijective (fun x => Floor.mul () P q A x (f x))) ↔ Test P q A) :=
  ⟨fun x => by cases x <;> exact ⟨rfl,rfl⟩,(Floor.bridge ()).trans (unified h c)⟩

variable (o : B) [Numbered B]

theorem unifiedThreeLayers (h : Grid.Support P) (c : Law P q A) :
    Denumerable (Compact.F G B) ∧
    (∀ x y z, Floor.mul o P q A (Floor.mul o P q A x y) z =
      Floor.mul o P q A x (Floor.mul o P q A y z)) ∧
    Regular (Floor.mul o P q A) ∧ NonInverse (Floor.mul o P q A) ∧
    Lines (Floor.mul o P q A) Compact.rank Compact.row Compact.col ∧
    (Graded (Floor.mul o P q A) Compact.rank ↔ Live A) ∧
    ((∃ f : Compact.F G B → Compact.F G B, Function.Bijective f ∧
      Function.Bijective (fun x => Floor.mul o P q A x (f x))) ↔
      Grid.Wide P ∨ (Gaps A ∧ East P A) ∨ (Holes A ∧ West P A) ∨ BoxTest P q A) :=
  ⟨Compact.denumerable ⟨tag,tagInj⟩,Floor.assoc o c,Floor.regular o q A h,
    Floor.nonInverse o P q A,Floor.coordinates o h c,Floor.gradedIff o h c,
    (Floor.bridge o).trans (unified h c)⟩

theorem omittedEnds (h : Grid.Support P) (c : Law P q A) (b : Gaps A) :
    HasCM (Floor.mul o P q A) ↔ Grid.Wide P ∨ Hall P A ∧ (ManyR A ∨ PlusOne P A) :=
  (Floor.bridge o).trans (eastIff h c b)

theorem omittedStarts (h : Grid.Support P) (c : Law P q A) (a : Holes A) :
    HasCM (Floor.mul o P q A) ↔ Grid.Wide P ∨ West P A :=
  (Floor.bridge o).trans (westIff h c a)

theorem doubleGaps (h : Grid.Support P) (c : Law P q A) (a : Holes A) (b : Gaps A) :
    HasCM (Floor.mul o P q A) ↔ Grid.Wide P :=
  (Floor.bridge o).trans (bothMissing h c a b)

theorem noAction (h : Grid.Support P) (c : Law P q A) (dead : ¬ Live A) :
    HasCM (Floor.mul o P q A) ↔ Grid.Wide P :=
  (Floor.bridge o).trans (zeroAction h c dead)

theorem doubleFinite (h : Grid.Support P) (c : Law P q A)
    (nw : ¬ Grid.Wide P) (a : ¬ Holes A) (b : ¬ Gaps A) :
    ∀ n, ∃ I J, Frame P A I J ∧ (∀ i, i ≤ n → I i) ∧ (∀ m, m ≤ n → J m) ∧
      (HasCM (Floor.mul o P q A) ↔ RawBox P q A I J) ∧
      ∃ U : List (Samples.Goal G), Samples.Targets I J U ∧
      ∀ s, (∀ x ∈ U, Samples.Sample (Samples.edges P q A x) (Samples.budget U.length) (s x)) →
      (HasCM (Floor.mul o P q A) ↔ Samples.check U s = true) := by
  intro n
  obtain ⟨I,J,w,x,y⟩ := frames h c nw a b n
  obtain ⟨U,t⟩ := Samples.targets (G := G) w.cs.1 w.bj
  have e := (Floor.bridge o).trans (windowIff h c nw w)
  exact ⟨I,J,w,x,y,e,U,t,fun _ s => e.trans (Samples.rawGiven t s)⟩

theorem commonWindow (h : Grid.Support P) (c : Law P q A)
    (u : Window.Common A) {n} (t : Window.Tail P A n) :
    HasCM (Floor.mul o P q A) ↔ Window.Compact P q A n :=
  (Floor.bridge o).trans (menu h c u t)

theorem recoverInner {a : Nat → Nat} {b : Nat → Nat → Nat} {d : Nat → Nat → Nat → G}
    (h : Grid.Support P) (c : Compat P a b q d) :
    Test P q (Inner.act P a b q d) ↔ Grid.Wide P ∨ Compact.Plus P a ∨ Grid.Extra P b :=
  (unified h (Inner.law c)).symm.trans (Inner.tight h c)

theorem bothBottomSizes (h : Grid.Support P) (c : Law P q A) :
    (HasCM (Floor.mul o P q A) ↔ Test P q A) ∧
    (HasCM (prod P q A) ↔ Test P q A ∨ Hall P A) ∧
    ((HasCM (prod P q A) ∧ ¬ HasCM (Floor.mul o P q A)) ↔
      ¬ Grid.Wide P ∧ ¬ ManyR A ∧ Hall P A ∧ ¬ PlusOne P A) := by
  rw [Floor.bridge o]
  exact ⟨unified h c,infiniteIff h c,exactLoss h c⟩

open Bi.TwinCross

theorem singleCross (q : Nat → Nat → G) :
    Bi.SameData (Floor.mul o (Grid.Cross 1) q (act q small))
      (Floor.mul o (Grid.Cross 1) q (act q large)) Compact.rank ∧
    (∀ b, Hall (Grid.Cross 1) (act q b) ∧ ¬ PlusOne (Grid.Cross 1) (act q b)) ∧
    ¬ HasCM (Floor.mul o (Grid.Cross 1) q (act q small)) ∧
    HasCM (Floor.mul o (Grid.Cross 1) q (act q large)) := by
  have h : Grid.Support (Grid.Cross 1) := Grid.crossSupport (by omega)
  refine ⟨Floor.sameGrid o h (lawSmall q) (lawLarge q) ⟨(0,0,0),0,trivial⟩ ⟨(0,0,0),0,trivial⟩,
    fun b => ⟨hall q b,fun e => notStrict q b (strictIffPlusOne.mpr e)⟩,?_,?_⟩
  · rw [Floor.bridge o,horizontalIff h (lawSmall q) (gapSmall q)]
    exact fun e => notStrict q small (((e.resolve_left (Grid.crossNarrow 1)).2).resolve_left (fewSmall q))
  rw [Floor.bridge o,horizontalIff h (lawLarge q) (gapLarge q)]
  exact .inr ⟨hall q large,.inl (manyLarge q)⟩

end Research
