import Twins

namespace Bi.Frequency
open Layers Lift
open scoped Classical

def table (l j : Nat) := l = 0 ∨ j < 2 ∨ (l = 1 ∧ j < 4)

def fav (often : Bool) (s : Nat × Nat) : Prop :=
  s.2 = 0 ∧ (often = true ∨ s.1 = 0)

def pick (x : Nat) := if x = 0 then 0 else 1

noncomputable def first (x : Nat) (p : Prop) (j : Nat) :=
  if j < 2 ∨ (p ∧ j < 4) then pick x else if j < 4 then 4 else j

noncomputable def last (p : Prop) (l : Nat) :=
  if l = 0 then 0 else if p then 1 else 2

noncomputable def family (G : Type) [Grp G] (often : Bool) : Act G where
  dom := fun _ _ => True
  a := fun t => first t.1 (fav often t.2)
  u := fun _ _ => Grp.one
  ran := fun _ _ => True
  b := fun t => last (fav often t.2)
  v := fun _ _ => Grp.one

theorem support : Grid.Support table :=
  ⟨fun _ => ⟨0,.inl rfl⟩,fun _ => ⟨0,.inr (.inl (by omega))⟩⟩

theorem narrow : ¬ Grid.Wide table := by
  intro w
  obtain ⟨l,j,a,b,h⟩ := w 4
  unfold table at h
  omega

theorem deep (j : Nat) : Grid.Deep table j ↔ j < 2 := by
  refine ⟨fun h => ?_,fun d n => ⟨n+1,by omega,.inr (.inl d)⟩⟩
  obtain ⟨l,t,u⟩ := h 1
  unfold table at u
  omega

theorem comp (x y : Nat) (p r : Prop) (j : Nat) :
    first x r j = first x p (first y r j) := by
  have u : pick y < 2 := by unfold pick; split <;> omega
  by_cases a : j < 2 ∨ (r ∧ j < 4)
  · simp [first,a,u]
  · by_cases b : j < 4
    · unfold first; grind
    · simp [first,b,show ¬ j < 2 by omega]

theorem compat (x : Nat) (p : Prop) (l j : Nat) :
    table l (first x p j) ↔ table (last p l) j := by
  have u : pick x < 2 := by unfold pick; split <;> omega
  by_cases a : l = 0
  · simp [last,table,a]
  by_cases w : p
  · simp only [first,last,table,a,w,ite_false,ite_true,true_and]
    grind
  · simp only [first,last,table,a,w,ite_false,false_and,or_false]
    grind

variable (G : Type) [Grp G]

theorem law (b : Bool) : Law table (unitQ G) (family G b) := by
  refine ⟨fun _ _ _ => by simp [family],?_,fun _ _ _ => by simp [family],?_,?_,fun _ _ _ _ _ => rfl⟩
  · exact fun t s j _ => ⟨comp t.1 s.1 (fav b t.2) (fav b s.2) j,(Grp.one_mul _).symm⟩
  · intro t s l _
    refine ⟨?_,(Grp.one_mul _).symm⟩
    simp only [family,mulT,last]
    split <;> simp <;> split <;> simp
  · intro t l j
    simp only [family,true_and]
    exact compat t.1 (fav b t.2) l j

theorem gaps (b : Bool) : Gaps (family G b) := by
  intro d
  refine ⟨d+3,by omega,fun t l _ => ?_⟩
  simp only [family,last]
  grind

theorem live (b : Bool) : Live (family G b) := ⟨(0,0,0),0,trivial⟩

theorem sameActions (b c : Bool) (t : T) :
    ∃ s, (family G b).a t = (family G c).a s ∧ (family G b).b t = (family G c).b s ∧
      (family G b).dom t = (family G c).dom s ∧ (family G b).ran t = (family G c).ran s ∧
      (family G b).u t = (family G c).u s ∧ (family G b).v t = (family G c).v s := by
  by_cases h : fav b t.2
  · refine ⟨(t.1,0,0),?_⟩
    have a : fav c (0,0) := by simp [fav]
    simp [family,h,a]
  · refine ⟨(t.1,0,1),?_⟩
    have a : ¬ fav c (0,1) := by simp [fav]
    simp [family,h,a]

def shift (i : Nat) := if i < 2 then i+2 else if i < 4 then i-2 else i

theorem twice (i : Nat) : shift (shift i) = i := by
  unfold shift
  grind

theorem enough : Hall table (family G true) := by
  intro X _
  refine ⟨shift,?_,fun i j _ _ e => (twice i).symm.trans ((congrArg shift e).trans (twice j))⟩
  intro i hi
  by_cases d : 2 ≤ i ∧ i < 4
  · exact .inl ((deep _).mpr (by unfold shift; grind))
  refine .inr ⟨i,hi,fun n => ⟨(i,n+1,0),codeBig _ _,trivial,?_⟩⟩
  simp only [family,first,fav,shift,pick,true_or,and_self,true_and]
  grind

theorem lack : ¬ Hall table (family G false) := by
  let X := fun i : Nat => i = 0 ∨ i = 2 ∨ i = 3
  intro h
  obtain ⟨f,into,inj⟩ := h X ⟨3,fun i u => by unfold X at u; omega⟩
  have small (i) (u : X i) : f i < 2 := by
    rcases into i u with d|⟨a,p,r⟩
    · exact (deep _).mp d
    obtain ⟨⟨x,y,z⟩,gt,_,e⟩ := r 0
    have no : ¬ (x = 0 ∧ y = 0 ∧ z = 0) := by
      rintro ⟨rfl,rfl,rfl⟩
      exact Nat.lt_irrefl 0 gt
    unfold X at p
    simp only [family,first,pick,fav] at e
    split at e <;> split at e <;> grind
  have s := small 0 (.inl rfl)
  have t := small 2 (.inr (.inl rfl))
  have v := small 3 (.inr (.inr rfl))
  have x := inj 0 2 (.inl rfl) (.inr (.inl rfl))
  have y := inj 0 3 (.inl rfl) (.inr (.inr rfl))
  have z := inj 2 3 (.inr (.inl rfl)) (.inr (.inr rfl))
  omega

end Bi.Frequency
