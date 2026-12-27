import Single
import Factors

namespace Bi
open Layers Lift Lift.S Lift.Count
open scoped Classical

def unitQ (G : Type) [Grp G] : Nat → Nat → G := fun _ _ => Grp.one

def forkAct (G : Type) [Grp G] (bad : Bool) : Act G where
  dom := fun _ _ => True
  a := fun _ j => if bad = true ∧ j = 1 then 2 else j
  u := fun _ _ => Grp.one
  ran := fun _ _ => True
  b := fun _ l => if l = 0 then 0 else 1
  v := fun _ _ => Grp.one

theorem forkLaw (G : Type) [Grp G] (b : Bool) :
    Law (Grid.Cross 1) (unitQ G) (forkAct G b) := by
  constructor
  · intro t s j
    exact ⟨fun _ => ⟨trivial,trivial⟩,fun _ => trivial⟩
  · intro t s j _
    by_cases d : b = true ∧ j = 1
    · obtain ⟨rfl,rfl⟩ := d
      exact ⟨rfl,(Grp.one_mul _).symm⟩
    · simp [forkAct,d,Grp.one_mul]
  · intro t s l
    exact ⟨fun _ => ⟨trivial,trivial⟩,fun _ => trivial⟩
  · intro t s l _
    by_cases d : l = 0 <;> simp [forkAct,d,Grp.one_mul]
  · intro t l j
    simp only [forkAct,Grid.Cross,true_and]
    split <;> split <;> omega
  · exact fun _ _ _ _ _ => rfl

theorem forkGaps (G : Type) [Grp G] (b : Bool) : Gaps (forkAct G b) := by
  intro d
  refine ⟨d+2,by omega,?_⟩
  intro t l _
  simp only [forkAct]
  split <;> omega

theorem forkLive (G : Type) [Grp G] (b : Bool) : Live (forkAct G b) :=
  ⟨(0,0,0),0,trivial⟩

theorem forkUniform (G : Type) [Grp G] (b : Bool) : UniformL (forkAct G b) :=
  fun _ _ _ => ⟨Iff.rfl,fun _ => rfl⟩

theorem forkMiss (G : Type) [Grp G] (b : Bool) (i : Nat) :
    (¬ Hit (forkAct G b) i) ↔ b = true ∧ i = 1 := by
  constructor
  · intro no
    exact Classical.byContradiction fun t =>
      no ⟨(0,0,0),i,trivial,ite_eq_right t⟩
  · rintro ⟨rfl,rfl⟩ ⟨t,j,_,e⟩
    simp only [forkAct,true_and] at e
    split at e <;> omega

/-- Both actions pass the criterion obtained by merely substituting the
union of first-coordinate images for the projection image. -/
theorem forkOld (G : Type) [Grp G] (b : Bool) :
    FitsIn (fun i => ¬ Hit (forkAct G b) i) (Grid.Deep (Grid.Cross 1)) := by
  refine ⟨fun _ => 0,fun _ _ => (Grid.crossDeep 1 0).mpr (by omega),?_⟩
  intro i j a d _
  exact ((forkMiss G b i).mp a).2.trans ((forkMiss G b j).mp d).2.symm

/-- The two targets 0 and 1 together can use only column 0. -/
theorem forkConflict (G : Type) [Grp G] (j : Nat) :
    (Grid.Deep (Grid.Cross 1) j ∨ ∃ i, (i = 0 ∨ i = 1) ∧ Reach (forkAct G true) i j)
      ↔ j = 0 := by
  rw [Grid.crossDeep]
  constructor
  · rintro (lt | ⟨i,d,e⟩)
    · omega
    obtain ⟨_,a⟩ := (Single.atTop (forkUniform G true) (0,0,0) i j).mp e
    simp only [forkAct,true_and] at a
    split at a <;> omega
  · exact fun e => .inl (by omega)

theorem forkHall (G : Type) [Grp G] (b : Bool) : Hall (Grid.Cross 1) (forkAct G b) ↔ b = false := by
  constructor
  · intro h
    cases b with
    | false => rfl
    | true =>
      obtain ⟨f,into,inj⟩ := h (fun i => i = 0 ∨ i = 1) ⟨1,fun _ t => by omega⟩
      have z := (forkConflict G _).mp (into 0 (.inl rfl))
      have o := (forkConflict G _).mp (into 1 (.inr rfl))
      exact (Nat.zero_ne_one (inj 0 1 (.inl rfl) (.inr rfl) (z.trans o.symm))).elim
  · rintro rfl
    exact (simplifyHall (forkLaw G false) (Grid.crossNarrow 1) (forkUniform G false)
      (0,0,0)).mpr ⟨fun _ _ => trivial,fun _ _ _ _ eq => eq⟩

theorem forkSame (G : Type) [Grp G] :
    SameData (prod (Grid.Cross 1) (unitQ G) (forkAct G false))
      (prod (Grid.Cross 1) (unitQ G) (forkAct G true)) rank :=
  sameGrid (Grid.crossSupport (by omega)) (forkLaw G false) (forkLaw G true)
    (forkLive G false) (forkLive G true)

instance unitGroup : Grp Unit where
  mul := fun _ _ => ()
  one := ()
  inv := fun _ => ()
  assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  inv_mul := fun _ => rfl
  mul_inv := fun _ => rfl

instance unitNumbered : Numbered Unit where
  size := 1
  index := fun _ => ⟨0,by omega⟩
  bij := ⟨fun {_ _} _ => rfl,fun i => ⟨(),Fin.ext (by change 0 = i.val; omega)⟩⟩

noncomputable def forkProduct := prod (Grid.Cross 1) (unitQ Unit) (forkAct Unit true)

def forkEnd : S Unit → Nat
  | mid _ _ m => m
  | _ => 0

/-- Outside at most two exceptional suffixes, each of the two target
cells requires exactly the same right argument, without any CM assumption. -/
theorem forkSlice (f : S Unit → S Unit) (m : Nat) (large : 2 ≤ m)
    (skip : ∀ i, i ≤ 1 → forkEnd (forkProduct (mid i () 0) (f (mid i () 0))) ≠ m)
    (i : Nat) (hi : i ≤ 1) (x : S Unit) (eq : forkProduct x (f x) = mid i () m) :
    f x = mid 0 () m := by
  have excluded : x ≠ mid i () 0 := by
    intro a
    subst x
    exact skip i hi (by rw [eq]; rfl)
  generalize fy : f x = y at eq ⊢
  cases x <;> cases y <;>
    simp [forkProduct,prod,base,forkAct,unitQ,Grid.Cross] at eq excluded ⊢
  · split at eq <;> omega
  · split at eq <;> omega
  · split at eq
    · simp at eq
      omega
    · cases eq

/-- A second proof in the trivial-group case bypasses Hall altogether. -/
theorem forkNoTrivial : ¬ HasCM forkProduct := by
  rintro ⟨f,hf,hp⟩
  let w := fun i => forkEnd (forkProduct (mid i () 0) (f (mid i () 0)))
  let m := w 0 + w 1 + 2
  have skip (i : Nat) (u : i ≤ 1) : w i ≠ m := by
    have t : i = 0 ∨ i = 1 := by omega
    unfold m
    rcases t with rfl|rfl <;> omega
  obtain ⟨x,a⟩ := hp.2 (mid 0 () m)
  obtain ⟨y,b⟩ := hp.2 (mid 1 () m)
  have v := forkSlice f m (by unfold m; omega) skip
  have eq := hf.1 ((v 0 (by omega) x a).trans (v 1 (by omega) y b).symm)
  subst y
  cases a.symm.trans b

end Bi
