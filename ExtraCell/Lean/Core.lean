import Bounds
import Marriage
import Design

namespace Bi
open Layers Lift Lift.S
open scoped Classical
variable {G : Type} {P : Nat → Nat → Prop} {A : Act G}

def Flex (A : Act G) (i : Nat) := ∀ n, ∃ j, n < j ∧ Reach A i j

def Core (P : Nat → Nat → Prop) (A : Act G) (i : Nat) : Prop :=
  ¬ Hit A i ∨ ∃ d, Grid.Deep P d ∧ ¬ Flex A d ∧ Reach A d i

theorem coreBound (nw : ¬ Grid.Wide P) (miss : Bdd (fun i => ¬ Hit A i)) :
    Bdd (fun i => Core P A i ∨ Grid.Deep P i) := by
  obtain ⟨r,h⟩ := miss
  obtain ⟨_,k,_,deep⟩ := Grid.narrow nw
  have localBd (i) : ∃ b, ¬ Flex A i → ∀ j, Reach A i j → j ≤ b := by
    by_cases f : Flex A i
    · exact ⟨0,fun nf => (nf f).elim⟩
    apply Classical.byContradiction
    intro bad
    apply f
    intro n
    apply Classical.byContradiction
    intro z
    exact bad ⟨n,fun _ j t => Nat.le_of_not_lt fun u => z ⟨j,u,t⟩⟩
  obtain ⟨s,hs⟩ := Grid.finiteBound (fun i => (localBd i).choose) k
  refine ⟨r+k+s,?_⟩
  rintro i ((u|⟨d,p,v,w⟩)|d)
  · have := h i u
    omega
  · have := Nat.le_trans ((localBd d).choose_spec v i w) (hs d (Nat.le_of_lt (deep d p)))
    omega
  · have := deep i d
    omega

variable [Grp G] {q : Nat → Nat → G}

theorem stays (c : Law P q A) {i j : Nat} (h : Core P A i) (e : Edge P A i j) :
    Core P A j ∨ Grid.Deep P j := by
  rcases e with d|t
  · exact .inr d
  rcases h with u|⟨d,p,v,w⟩
  · exact (u (reaches t)).elim
  by_cases k : Hit A j
  · exact .inl (.inr ⟨d,p,v,composeReach c k w t⟩)
  · exact .inl (.inl k)

def CoreMatch (P : Nat → Nat → Prop) (A : Act G) :=
  ∃ f : Nat → Nat, (∀ i, Core P A i → Edge P A i (f i)) ∧
    ∀ i j, Core P A i → Core P A j → f i = f j → i = j

omit [Grp G] in
theorem reduceHall (nw : ¬ Grid.Wide P) (h : Hall P A) :
    Bdd (fun i => ¬ Hit A i) ∧ CoreMatch P A := by
  have m := boundedMiss nw h
  obtain ⟨b,t⟩ := coreBound nw m
  refine ⟨m,marriage (R := Edge P A) ⟨b,fun i z => t i (.inl z)⟩ ?_⟩
  intro Y sub
  obtain ⟨f,u,v⟩ := h Y ⟨b,fun i z => t i (.inl (sub i z))⟩
  refine ⟨f,?_,v⟩
  intro i y
  rcases u i y with d|⟨a,p,r⟩
  · exact ⟨i,y,.inl d⟩
  · exact ⟨a,p,.inr r⟩

theorem layout (c : Law P q A) (nw : ¬ Grid.Wide P)
    (m : Bdd (fun i => ¬ Hit A i)) (h : CoreMatch P A) :
    ∃ π : Nat → Nat, Function.Bijective π ∧ ∃ b,
      (∀ j, b < j → π j = j ∧ Hit A j) ∧
      ∀ i, ¬ Edge P A i (π i) → i ≤ b ∧ Flex A i := by
  let K := fun i => Core P A i ∨ Grid.Deep P i
  have bk : Bdd K := coreBound nw m
  obtain ⟨f,u,v⟩ := h
  obtain ⟨π,bij,agree,fix⟩ := permCore bk (fun i t => .inl t)
    (fun i t => stays c t (u i t)) v
  obtain ⟨b,bd⟩ := bk
  have outside (j) (n : ¬ K j) : π j = j ∧ Hit A j :=
    ⟨fix j n,Classical.byContradiction fun z => n (.inl (.inl z))⟩
  refine ⟨π,bij,b,fun j l => outside j (fun t => Nat.not_lt_of_ge (bd j t) l),?_⟩
  intro i no
  have x : ¬ Core P A i := fun a => no (by rw [agree i a]; exact u i a)
  have hit : Hit A i := Classical.byContradiction fun t => x (.inl t)
  have d : Grid.Deep P i := by
    apply Classical.byContradiction
    intro nd
    have e := fix i (fun z => z.elim x nd)
    exact no (.inr (by rw [e]; exact selfReach c hit))
  exact ⟨bd i (.inr d),Classical.byContradiction fun nf =>
    x (.inr ⟨i,d,nf,selfReach c hit⟩)⟩

variable [Numbered G]

omit [Grp G] in
theorem stabilize {i j} (h : Reach A i j) : ∃ w, Plenty A i j w := by
  apply Classical.byContradiction
  intro bad
  have bound (w : G) : ∃ b, ∀ t, A.dom t j → A.a t j = i → A.u t j = w → tn t ≤ b := by
    apply Classical.byContradiction
    intro z
    apply bad
    refine ⟨w,?_⟩
    intro n
    apply Classical.byContradiction
    intro e
    exact z ⟨n,fun t d a u => Nat.le_of_not_lt fun g => e ⟨t,g,d,a,u⟩⟩
  obtain ⟨B,bd⟩ := Count.boundTags (fun w => (bound w).choose)
  obtain ⟨t,g,d,a⟩ := h B
  exact Nat.not_lt_of_ge (Nat.le_trans ((bound _).choose_spec t d a rfl) (bd _)) g

end Bi
