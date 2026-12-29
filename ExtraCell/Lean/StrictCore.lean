import Strict

namespace Bi
open Layers Lift Lift.Count
open scoped Classical

variable {G : Type} {P : Nat → Nat → Prop} {q : Nat → Nat → G} {A : Act G}

/-- A new point w disjoint from X models the extra unit. No condition
    is imposed for empty X. -/
def PlusOne (P : Nat → Nat → Prop) (A : Act G) : Prop :=
  ∀ X : Nat → Prop, Bdd X → (∃ i, X i) → ∀ w, ¬ X w →
    FitsIn (fun i => X i ∨ i = w) (fun j => Grid.Deep P j ∨ ∃ i, X i ∧ Reach A i j)

theorem addPoint {X Y : Nat → Prop} {w d : Nat} (ok : ¬ X w) (p : Y d)
    (u : FitsIn X (fun i => Y i ∧ i ≠ d)) :
    FitsIn (fun i => X i ∨ i = w) Y := by
  obtain ⟨f,v,h⟩ := u
  refine ⟨fun i => if i = w then d else f i,?_,?_⟩
  · rintro i (x|rfl)
    · simp only [ite_eq_right (show i ≠ w from fun e => ok (e ▸ x))]
      exact (v _ x).1
    simpa only [ite_true] using p
  rintro i j (x|rfl) (y|rfl) e
  · simp only [ite_eq_right (show i ≠ w from fun a => ok (a ▸ x)),
        ite_eq_right (show j ≠ w from fun a => ok (a ▸ y))] at e
    exact h _ _ x y e
  · simp only [ite_true,ite_eq_right (show i ≠ j from fun a => ok (a ▸ x))] at e
    exact ((v _ x).2 e).elim
  · simp only [ite_true,ite_eq_right (show j ≠ i from fun a => ok (a ▸ y))] at e
    exact ((v _ y).2 e.symm).elim
  · rfl

theorem strictIffPlusOne : Strict P A ↔ PlusOne P A := by
  constructor
  · rintro h X fin ⟨i,x⟩ w y
    obtain ⟨f,u,_⟩ := strictHall h X fin
    exact addPoint y (u i x) (h X fin (f i))
  intro h X fin d
  by_cases e : ∃ i, X i
  · obtain ⟨b,v⟩ := fin
    have z : ¬ X (b+1) := fun u => Nat.not_succ_le_self _ (v _ u)
    exact reserveOne z (h X ⟨b,v⟩ e _ z) d
  exact ⟨id,fun i u => (e ⟨i,u⟩).elim,fun _ _ _ _ u => u⟩

def CoreAvoid (P : Nat → Nat → Prop) (A : Act G) (d : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ i, Core P A i → Edge P A i (f i) ∧ f i ≠ d) ∧
    ∀ i j, Core P A i → Core P A j → f i = f j → i = j

theorem deepExists (h : Grid.Support P) (nw : ¬ Grid.Wide P) :
    ∃ d, Grid.Deep P d := by
  obtain ⟨b,_,deep,_⟩ := Grid.narrow nw
  obtain ⟨d,t⟩ := h.rows (b+1)
  exact ⟨d,deep _ _ (Nat.lt_succ_self _) t⟩

variable [Grp G]

/- It suffices to avoid just one specified deep column. The core's
   images stay inside Core ∪ Deep. A rigid target outside the core
   is hit and not deep, hence can use its own column. A single flexible
   target already gives the union of neighbours infinite capacity. -/
theorem strictByCore (c : Law P q A) (nw : ¬ Grid.Wide P) {d : Nat}
    (dd : Grid.Deep P d) :
    Strict P A ↔ Bdd (fun i => ¬ Hit A i) ∧ CoreAvoid P A d := by
  constructor
  · intro h
    have miss := boundedMiss nw (strictHall h)
    obtain ⟨b,v⟩ := coreBound nw miss
    exact ⟨miss,strictMatch h ⟨b,fun i x => v i (.inl x)⟩ d⟩
  rintro ⟨_,f,u,v⟩
  apply strictIffPlusOne.mpr
  intro X _ _ w z
  by_cases rich : ∃ i, X i ∧ Flex A i
  · obtain ⟨i,x,h⟩ := rich
    obtain ⟨a,inj,p⟩ := allocate (num := id) (id : Nat → Nat)
      (fun {_ _} e => e) (fun _ => Reach A i) (fun _ => h)
    exact ⟨a,fun _ _ => .inr ⟨i,x,p _⟩,fun _ _ _ _ e => inj e⟩
  have out (i) (x : X i) (k : ¬ Core P A i) : Reach A i i ∧ ¬ Grid.Deep P i := by
    have hit : Hit A i := Classical.byContradiction fun t => k (.inl t)
    have r := selfReach c hit
    exact ⟨r,fun t => k (.inr ⟨i,t,fun p => rich ⟨i,x,p⟩,r⟩)⟩
  have diff (i j) (a : Core P A i) (y : X j) (b : ¬ Core P A j) : f i ≠ j := by
    intro e
    have r := stays c a (u i a).1
    rw [e] at r
    exact r.elim b (out j y b).2
  refine addPoint z (.inl dd) ⟨fun i => if Core P A i then f i else i,?_,?_⟩
  · intro i x
    by_cases a : Core P A i
    · simp only [ite_eq_left a]
      refine ⟨?_,(u i a).2⟩
      exact (u i a).1.imp id (fun r => ⟨i,x,r⟩)
    simp only [ite_eq_right a]
    exact ⟨.inr ⟨i,x,(out i x a).1⟩,fun e => (out i x a).2 (e.symm ▸ dd)⟩
  intro i j x y e
  dsimp only at e
  split at e <;> split at e
  · exact v i j (by assumption) (by assumption) e
  · exact (diff i j (by assumption) y (by assumption) e).elim
  · exact (diff j i (by assumption) x (by assumption) e.symm).elim
  · exact e

end Bi
