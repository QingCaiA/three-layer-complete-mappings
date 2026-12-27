import Exchange
import Demand
import Realize
import Dual
import Distribute
import Serve
import Algebra

namespace Bi
open Layers Lift

def Holes {G : Type} (A : Act G) : Prop := ∀ n, ∃ i, n < i ∧ ¬ Hit A i
def Many {G : Type} (A : Act G) : Prop := ∀ n, ∃ i, n < i ∧ Hit A i

def Clean {G : Type} (P : Nat → Nat → Prop) (A : Act G) (s : T) :=
  (∀ j, ¬ Grid.Deep P j → A.dom s j) ∧
    ∀ j k, ¬ Grid.Deep P j → ¬ Grid.Deep P k → A.a s j = A.a s k → j = k

variable {G : Type} [Grp G] [Numbered G] {P : Nat → Nat → Prop}
  {q : Nat → Nat → G} {A : Act G}

theorem viaCore (h : Grid.Support P) (c : Law P q A) (nw : ¬ Grid.Wide P)
    (m : Bdd (fun i => ¬ Hit A i)) (f : CoreMatch P A) : HasCM (prod P q A) := by
  obtain ⟨π,u,b,v,w⟩ := layout c nw m f
  exact realize (rewire c h π u b v w)

theorem horizontal (h : Grid.Support P) (c : Law P q A) (e : Grid.Wide P ∨ Hall P A) :
    HasCM (prod P q A) := by
  by_cases w : Grid.Wide P
  · exact realize (wideDesign A h w)
  obtain ⟨m,f⟩ := reduceHall w (e.resolve_left w)
  exact viaCore h c w m f

theorem bySets (h : Grid.Support P) (c : Law P q A) (om : Gaps A) :
    HasCM (prod P q A) ↔ Grid.Wide P ∨ Hall P A := by
  refine ⟨fun cm => ?_,horizontal h c⟩
  by_cases w : Grid.Wide P
  · exact .inl w
  · exact .inr (hallNecessary c w om cm)

theorem byCore (h : Grid.Support P) (c : Law P q A) (om : Gaps A) (nw : ¬ Grid.Wide P) :
    HasCM (prod P q A) ↔ Bdd (fun i => ¬ Hit A i) ∧ CoreMatch P A :=
  ⟨fun cm => reduceHall nw (hallNecessary c nw om cm),fun e => viaCore h c nw e.1 e.2⟩

theorem byLeft (h : Grid.Support P) (c : Law P q A) (u : UniformL A) (s : T) (om : Gaps A) :
    HasCM (prod P q A) ↔ Grid.Wide P ∨ Clean P A s := by
  by_cases w : Grid.Wide P
  · exact ⟨fun _ => .inl w,fun _ => horizontal h c (.inl w)⟩
  exact (bySets h c om).trans (or_congr Iff.rfl (simplifyHall c w u s))

theorem vertical (h : Grid.Support P) (c : Law P q A) (u : UniformR A) (s : T)
    (many : Many A) (good : Clear P A s) : HasCM (prod P q A) := by
  obtain ⟨π,bij,f⟩ := rightPerm c u s good
  exact serve c h (distribute q many π bij f)

theorem byRight (h : Grid.Support P) (c : Law P q A) (u : UniformR A) (s : T) (m : Holes A) :
    HasCM (prod P q A) ↔ Grid.Wide P ∨ (Many A ∧ Clear P A s) := by
  by_cases w : Grid.Wide P
  · exact ⟨fun _ => .inl w,fun _ => horizontal h c (.inl w)⟩
  refine ⟨fun f => .inr (rightNeed c w u s m f),fun f => ?_⟩
  obtain ⟨a,b⟩ := f.resolve_left w
  exact vertical h c u s a b

theorem zeroClass (h : Grid.Support P) (c : Law P q A) (dead : ¬ Live A) :
    HasCM (prod P q A) ↔ Grid.Wide P := by
  refine ⟨fun cm => ?_,fun w => horizontal h c (.inl w)⟩
  have om : Gaps A := by
    intro d
    exact ⟨d+1,Nat.lt_succ_self _,fun t l p =>
      (((nonzeroIff h c t).mpr ⟨l,p⟩).elim (fun j d => (dead ⟨t,j,d⟩).elim))⟩
  apply Classical.byContradiction
  intro nw
  obtain ⟨n,b⟩ := ((byCore h c om nw).mp cm).1
  exact Nat.not_succ_le_self n (b (n+1) fun ⟨t,j,d,_⟩ => dead ⟨t,j,d⟩)

end Bi
