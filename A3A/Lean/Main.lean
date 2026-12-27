import Tails
import ExtendHigh
import ExtendLow
import Compact
import Frequency

namespace Research
open Bi Bi.Window Layers Lift

variable {G : Type} [Grp G] [Numbered G] {P : Nat → Nat → Prop}
  {q : Nat → Nat → G} {A : Act G}

theorem generalAction (h : Grid.Support P) (c : Law P q A) (live : Live A) (om : Gaps A) :
    Denumerable (S G) ∧ Regular (prod P q A) ∧ NonInverse (prod P q A) ∧
    (∀ x y z, prod P q A (prod P q A x y) z = prod P q A x (prod P q A y z)) ∧
    Graded (prod P q A) rank ∧ Lines (prod P q A) rank row col ∧
    ((∃ f : S G → S G, Function.Bijective f ∧
      Function.Bijective (fun x => prod P q A x (f x))) ↔
       Grid.Wide P ∨ ∀ X : Nat → Prop, (∃ b, ∀ i, X i → i ≤ b) →
       Count.FitsIn X (fun j => Grid.Deep P j ∨
        ∃ i, X i ∧ ∀ n, ∃ t, n < tn t ∧ A.dom t j ∧ A.a t j = i)) :=
  ⟨denumerable ⟨tag,tagInj⟩,Bi.regular q A h,Bi.nonInverse P q A,Bi.assoc c,
    Bi.graded h c live,Bi.coordinates h c live,bySets h c om⟩

theorem finiteCore (h : Grid.Support P) (c : Law P q A) (om : Gaps A) (nw : ¬ Grid.Wide P) :
    HasCM (prod P q A) ↔ Bdd (fun i => ¬ Hit A i) ∧
      Bdd (fun i => Core P A i ∨ Grid.Deep P i) ∧ CoreMatch P A := by
  rw [byCore h c om nw]
  exact ⟨fun t => ⟨t.1,coreBound nw t.1,t.2⟩,fun t => ⟨t.1,t.2.2⟩⟩

theorem fixedLeft (h : Grid.Support P) (c : Law P q A) (u : UniformL A)
    (s : T) (om : Gaps A) :
    HasCM (prod P q A) ↔ Grid.Wide P ∨
    ((∀ j, ¬ Grid.Deep P j → A.dom s j) ∧
      ∀ j k, ¬ Grid.Deep P j → ¬ Grid.Deep P k → A.a s j = A.a s k → j = k) :=
  byLeft h c u s om

theorem fixedRight (h : Grid.Support P) (c : Law P q A) (u : UniformR A)
    (s : T) (holes : Holes A) :
    HasCM (prod P q A) ↔ Grid.Wide P ∨
    ((∀ n, ∃ i, n < i ∧ Hit A i) ∧ (∀ l, ¬ Grid.Rich P l → A.ran s l) ∧
      ∀ l k, ¬ Grid.Rich P l → ¬ Grid.Rich P k → A.b s l = A.b s k → l = k) :=
  byRight h c u s holes

theorem finiteMenu (h : Grid.Support P) (u : Common A) {n} (tail : Tail P A n) :
    HasCM (prod P q A) ↔ Compact P q A n := by
  rw [compactIff tail]
  refine ⟨normalize u tail,fun w => ?_⟩
  obtain ⟨l,r,s,t,b⟩ := low h tail w
  exact high h tail s t b

theorem oneBitranslation (h : Grid.Support P) (c : Law P q A) (u : Common A) (s : T) :
    HasCM (prod P q A) ↔ Grid.Wide P ∨
    (Gaps A ∧ Clean P A s) ∨
    (¬ Gaps A ∧ Holes A ∧ Many A ∧ Clear P A s) ∨
    (¬ Gaps A ∧ ¬ Holes A ∧ ∃ n, Tail P A n ∧ Compact P q A n) := by
  constructor
  · intro cm
    by_cases nw : Grid.Wide P
    · exact .inl nw
    by_cases om : Gaps A
    · exact .inr (.inl ⟨om,((byLeft h c (uniformL u) s om).mp cm).resolve_left nw⟩)
    by_cases z : Holes A
    · exact .inr (.inr (.inl ⟨om,z,((byRight h c (uniformR u) s z).mp cm).resolve_left nw⟩))
    obtain ⟨n,t⟩ := tails c u nw z om
    exact .inr (.inr (.inr ⟨om,z,n,t,(finiteMenu h u t).mp cm⟩))
  · rintro (w|⟨g,d⟩|⟨_,m,a,r⟩|⟨_,_,n,t,f⟩)
    · exact Bi.horizontal h c (.inl w)
    · exact (byLeft h c (uniformL u) s g).mpr (.inr d)
    · exact Bi.vertical h c (uniformR u) s a r
    · exact (finiteMenu h u t).mpr f

theorem fork (G : Type) [Grp G] [Numbered G] :
    SameData (prod (Grid.Cross 1) (unitQ G) (forkAct G false))
      (prod (Grid.Cross 1) (unitQ G) (forkAct G true)) rank ∧
    HasCM (prod (Grid.Cross 1) (unitQ G) (forkAct G false)) ∧
    ¬ HasCM (prod (Grid.Cross 1) (unitQ G) (forkAct G true)) := by
  have f (b) := bySets (Grid.crossSupport (by omega)) (forkLaw G b) (forkGaps G b)
  refine ⟨forkSame G,(f false).mpr (.inr ((forkHall G false).mpr rfl)),fun u => ?_⟩
  cases (forkHall G true).mp (((f true).mp u).resolve_left (Grid.crossNarrow 1))

open Bi.Frequency

theorem frequency (G : Type) [Grp G] [Numbered G] :
    SameData (prod table (unitQ G) (family G true)) (prod table (unitQ G) (family G false)) rank ∧
    HasCM (prod table (unitQ G) (family G true)) ∧
    ¬ HasCM (prod table (unitQ G) (family G false)) := by
  exact ⟨Bi.sameGrid support (law G true) (law G false) (live G true) (live G false),
    Bi.horizontal support (law G true) (.inr (enough G)),
    fun u => lack G (hallNecessary (law G false) narrow (gaps G false) u)⟩

end Research
