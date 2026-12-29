import Guard
import StrictClosure
import StrictCore
import StrictInner

namespace Bi.Weave
open Layers Lift
open scoped Classical

variable {G : Type} [Grp G]

def Room (P : Nat → Nat → Prop) (A : Act G) (I : Nat → Prop) (m : Nat) :=
  ∀ d, I d → ∃ f, Plan P A I m f ∧ ∀ i g y, Need I A i → f i g ≠ some (d,y)

variable {P : Nat → Nat → Prop} {q : Nat → Nat → G} {A : Act G} {I : Nat → Prop}

theorem hitRoom {m : Nat} (h : ¬ MissEnd A m) : Room P A I m := by
  intro d _
  refine ⟨fun _ _ => none,⟨fun _ _ _ => .inl ⟨h,rfl⟩,?_⟩,?_⟩
  · intro _ _ _ _ _ _ _ _ e
    cases e
  · intro _ _ _ _ e
    cases e

variable [Numbered G]

/-- One stable multiplier for each matched edge works simultaneously
for all tags. The right label is obtained by left division. -/
private theorem chartOfMatch (m : Nat)
    (closed : ∀ i j, Need I A i → Edge P A i j → I j)
    {a : Nat → Nat} (ad : ∀ i, Need I A i → Edge P A i (a i))
    (ai : ∀ i j, Need I A i → Need I A j → a i = a j → i = j) :
    ∃ f, Plan P A I m f ∧ ∀ i g, ∃ y, f i g = some (a i,y) := by
  have choose (i) : ∃ w, Need I A i → Grid.Deep P (a i) ∨ Plenty A i (a i) w := by
    by_cases h : Need I A i
    · rcases ad i h with d|r
      · exact ⟨Grp.one,fun _ => .inl d⟩
      obtain ⟨w,p⟩ := stabilize r
      exact ⟨w,fun _ => .inr p⟩
    exact ⟨Grp.one,fun e => (h e).elim⟩
  let u := fun i => (choose i).choose
  let y := fun i g => Grp.inv (u i) * g
  have cancel (i g) : u i * y i g = g := by
    unfold y
    rw [← Grp.assoc,Grp.mul_inv,Grp.one_mul]
  refine ⟨fun i g => some (a i,y i g),⟨?_,?_⟩,fun i g => ⟨y i g,rfl⟩⟩
  · intro i g h
    refine .inr ⟨a i,y i g,closed i _ h (ad i h),rfl,?_⟩
    exact ((choose i).choose_spec h).imp id (fun p => ⟨u i,p,cancel i g⟩)
  · intro i g k w j z hi hk e t
    obtain ⟨aik,d⟩ := Prod.mk.inj (Option.some.inj (e.trans t.symm))
    obtain rfl := ai _ _ hi hk aik
    exact ⟨rfl,(cancel i g).symm.trans ((congrArg (fun b => u i * b) d).trans (cancel i w))⟩

theorem horizontalPlans (h : Grid.Support P) (c : Law P q A) (nw : ¬ Grid.Wide P)
    (hall : Hall P A) (more : ManyR A ∨ Strict P A) :
    ∃ I, ClosedSide A I ∧ (∀ l, ∃ j, I j ∧ P l j) ∧
      (∀ m, ∃ f, Plan P A I m f ∧ ∀ i g, Need I A i → f i g ≠ none) ∧
      ∀ n, ∃ m, n < m ∧ Room P A I m := by
  obtain ⟨b,rows⟩ := rowsBound h nw
  obtain ⟨I,cs,inc,_,closed⟩ := closeDeep c nw hall b
  obtain ⟨k,bound⟩ := cs.1
  have fin : Bdd (Need I A) := ⟨k,fun i e => bound i e.1⟩
  refine ⟨I,cs,?_,?_,?_⟩
  · intro l
    obtain ⟨j,u,p⟩ := rows l
    exact ⟨j,inc j u,p⟩
  · intro m
    have matchable (Y) (sub : ∀ i, Y i → Need I A i) :
        Count.FitsIn Y (Neigh (Edge P A) Y) := by
      obtain ⟨f,u,v⟩ := hall Y ⟨k,fun i e => bound i (sub i e).1⟩
      refine ⟨f,?_,v⟩
      intro i e
      rcases u i e with d|⟨j,w,r⟩
      · exact ⟨i,e,.inl d⟩
      · exact ⟨j,w,.inr r⟩
    obtain ⟨a,ad,ai⟩ := marriage fin matchable
    obtain ⟨f,p,w⟩ := chartOfMatch m closed ad ai
    refine ⟨f,p,?_⟩
    intro i g _ e
    obtain ⟨_,z⟩ := w i g
    cases e.symm.trans z
  · intro n
    rcases more with many|strict
    · obtain ⟨t,l,d,u⟩ := many n
      exact ⟨A.b t l,d,hitRoom (fun z => z t l u rfl)⟩
    refine ⟨n+1,Nat.lt_succ_self _,?_⟩
    intro d _
    obtain ⟨a,ad,ai⟩ := strictMatch strict fin d
    obtain ⟨f,p,w⟩ := chartOfMatch (n+1) closed (a := a) (fun i u => (ad i u).1) ai
    refine ⟨f,p,?_⟩
    intro i g y u e
    obtain ⟨_,z⟩ := w i g
    exact (ad i u).2 (Prod.mk.inj (Option.some.inj (z.symm.trans e))).1

end Bi.Weave
