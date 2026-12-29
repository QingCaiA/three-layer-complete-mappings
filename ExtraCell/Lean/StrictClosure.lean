import Strict
import Branches

namespace Bi
open Layers Lift

variable {G : Type} {P : Nat → Nat → Prop} {q : Nat → Nat → G} {A : Act G}

def ClosedSide (A : Act G) (I : Nat → Prop) : Prop :=
  Bdd I ∧ (∀ i, ¬ I i → Hit A i) ∧
    ∀ i j, I i → ¬ I j → ∀ t, A.dom t j → A.a t j = i → Flex A i

theorem ClosedSide.edge {I : Nat → Prop} (cs : ClosedSide A I)
    (ds : ∀ j, Grid.Deep P j → I j) {i j : Nat}
    (a : I i ∧ ¬ Flex A i) (e : Edge P A i j) : I j := by
  rcases e with d|r
  · exact ds j d
  obtain ⟨t,_,u,v⟩ := r 0
  exact Classical.byContradiction fun no => a.2 (cs.2.2 i j a.1 no t u v)

theorem holesBound (m : ¬ Holes A) : Bdd (fun i => ¬ Hit A i) := by
  apply Classical.byContradiction
  intro bad
  apply m
  intro n
  apply Classical.byContradiction
  intro no
  exact bad ⟨n,fun i u => Nat.le_of_not_lt fun k => no ⟨i,k,u⟩⟩

theorem finiteSources (A : Act G) (i : Nat) :
    ∃ b, ¬ Flex A i → ∀ j, Reach A i j → j ≤ b := by
  by_cases f : Flex A i
  · exact ⟨0,fun nf => (nf f).elim⟩
  apply Classical.byContradiction
  intro bad
  apply f
  intro n
  apply Classical.byContradiction
  intro z
  exact bad ⟨n,fun _ j t => Nat.le_of_not_lt fun u => z ⟨j,u,t⟩⟩

variable [Grp G]

/- Only one round of closure is required. A source outside the enlarged
   set is hit, so even a single observed action from it recurs infinitely
   often. Composition then returns directly to the original prefix. -/
theorem closeSide (c : Law P q A) (m : ¬ Holes A) (n : Nat) :
    ∃ I, ClosedSide A I ∧ ∀ i, i ≤ n → I i := by
  obtain ⟨b,miss⟩ := holesBound m
  let r := max b n
  let I := fun i => i ≤ r ∨ ∃ d, d ≤ r ∧ ¬ Flex A d ∧ Reach A d i
  have hit (j) (v : ¬ I j) : Hit A j :=
    Classical.byContradiction fun no => v (.inl (Nat.le_trans (miss j no) (Nat.le_max_left _ _)))
  obtain ⟨s,hs⟩ := Grid.finiteBound (fun i => (finiteSources A i).choose) r
  refine ⟨I,⟨⟨max r s,?_⟩,hit,?_⟩,fun _ a => .inl (Nat.le_trans a (Nat.le_max_right _ _))⟩
  · rintro j (u|⟨d,p,v,w⟩)
    · exact Nat.le_trans u (Nat.le_max_left _ _)
    exact Nat.le_trans ((finiteSources A d).choose_spec v j w)
      (Nat.le_trans (hs d p) (Nat.le_max_right _ _))
  intro i j a z t u e
  have h := hit j z
  have rj := manyOfHit c h t u e
  apply Classical.byContradiction
  intro no
  apply z
  rcases a with p|⟨d,p,v,w⟩
  · exact .inr ⟨i,p,no,rj⟩
  exact .inr ⟨d,p,v,composeReach c h w rj⟩

theorem closeDeep (c : Law P q A) (nw : ¬ Grid.Wide P) (hall : Hall P A) (n : Nat) :
    ∃ I, ClosedSide A I ∧ (∀ i, i ≤ n → I i) ∧ (∀ j, Grid.Deep P j → I j) ∧
      ∀ i j, (I i ∧ ¬ Flex A i) → Edge P A i j → I j := by
  obtain ⟨_,k,_,small⟩ := Grid.narrow nw
  obtain ⟨b,miss⟩ := boundedMiss nw hall
  have no : ¬ Holes A := by
    intro h
    obtain ⟨i,gt,u⟩ := h b
    exact Nat.not_lt_of_ge (miss i u) gt
  obtain ⟨I,cs,inc⟩ := closeSide c no (max n k)
  have ds (j) (d : Grid.Deep P j) : I j :=
    inc _ (Nat.le_trans (Nat.le_of_lt (small j d)) (Nat.le_max_right _ _))
  exact ⟨I,cs,fun i t => inc i (Nat.le_trans t (Nat.le_max_left _ _)),ds,
    fun _ _ => cs.edge ds⟩

end Bi
