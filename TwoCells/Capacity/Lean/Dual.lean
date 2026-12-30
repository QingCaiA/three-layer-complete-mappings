import Single
import Block

namespace Bi
open Layers Lift

def UniformR {G : Type} (A : Act G) : Prop :=
  ∀ t s l, (A.ran t l ↔ A.ran s l) ∧ (A.ran t l → A.b t l = A.b s l)

def Clear {G : Type} (P : Nat → Nat → Prop) (A : Act G) (s : T) : Prop :=
  (∀ l, ¬ Grid.Rich P l → A.ran s l) ∧
    ∀ l k, ¬ Grid.Rich P l → ¬ Grid.Rich P k → A.b s l = A.b s k → l = k

variable {G : Type} {P : Nat → Nat → Prop} {q : Nat → Nat → G} {A : Act G}

namespace Dual

/-- Freeze a single idempotent action, exchange the two index sets and
discard all labels. Only the support and the partial maps enter Hall. -/
def turn [Grp G] (A : Act G) (s : T) : Act G where
  dom := fun _ => A.ran s
  a := fun _ => A.b s
  u := fun _ _ => Grp.one
  ran := fun _ => A.dom s
  b := fun _ => A.a s
  v := fun _ _ => Grp.one

variable [Grp G]

theorem uniform (A : Act G) (s : T) : UniformL (turn A s) :=
  fun _ _ _ => ⟨Iff.rfl,fun _ => rfl⟩

theorem law (c : Law P q A) (s : T) :
    Law (fun j l => P l j) (fun _ _ => Grp.one) (turn A s) where
  ld _ _ l := c.rd s s l
  left _ _ l d := ⟨(c.right s s l d).1,(Grp.one_mul _).symm⟩
  rd _ _ j := c.ld s s j
  right _ _ j d := ⟨(c.left s s j d).1,(Grp.one_mul _).symm⟩
  link _ j l := (c.link s l j).symm
  label _ _ _ _ _ := rfl

theorem dualHall (P : Nat → Nat → Prop) (u : UniformR A) (s : T) :
    Hall (fun j l => P l j) (turn A s) ↔
    ∀ E : Nat → Prop, (∃ r, ∀ m, E m → m ≤ r) →
      Count.FitsIn E (fun l => Grid.Rich P l ∨ ∃ t, A.ran t l ∧ E (A.b t l)) := by
  constructor
  · intro h E bd
    obtain ⟨f,into,inj⟩ := h E bd
    refine ⟨f,?_,inj⟩
    intro m hm
    rcases into m hm with d|⟨n,hn,a⟩
    · exact .inl d
    obtain ⟨v,e⟩ := (Single.atTop (uniform A s) s n (f m)).mp a
    change A.b s (f m) = n at e
    exact .inr ⟨s,v,e.symm ▸ hn⟩
  · intro h E bd
    obtain ⟨f,into,inj⟩ := h E bd
    refine ⟨f,?_,inj⟩
    intro m hm
    rcases into m hm with d|⟨t,v,a⟩
    · exact .inl d
    exact .inr ⟨_,a,(Single.atTop (uniform A s) s _ _).mpr
      ⟨(u t s _).1.mp v,((u t s _).2 v).symm⟩⟩

theorem tail (c : Law P q A) (nw : ¬ Grid.Wide P) (u : UniformR A) (s : T)
    (h : Hall (fun j l => P l j) (turn A s)) :
    ∃ r, ∀ t l, r < l → A.ran t l ∧ A.b t l = l := by
  obtain ⟨r,_,hit⟩ := Single.tail (Grid.transposeNarrow nw) h
  refine ⟨r,?_⟩
  intro t l hl
  obtain ⟨d,e⟩ := (Single.atTop (uniform A s) s l l).mp
    (selfReach (law c s) (hit l (Nat.le_of_lt hl)))
  exact ⟨(u s t l).1.mp d,((u s t l).2 d).symm.trans e⟩

end Dual

variable [Grp G]

theorem simplifyRight (c : Law P q A) (nw : ¬ Grid.Wide P) (u : UniformR A) (s : T) :
    (∀ E : Nat → Prop, (∃ r, ∀ m, E m → m ≤ r) →
      Count.FitsIn E (fun l => Grid.Rich P l ∨ ∃ t, A.ran t l ∧ E (A.b t l))) ↔
      Clear P A s :=
  (Dual.dualHall P u s).symm.trans
    (simplifyHall (Dual.law c s) (Grid.transposeNarrow nw) (Dual.uniform A s) s)

theorem rightPerm (c : Law P q A) (u : UniformR A) (s : T) (h : Clear P A s) :
    ∃ π : Nat → Nat, Function.Bijective π ∧
      ∀ m, ¬ Grid.Rich P (π m) → ∀ t, A.ran t (π m) ∧ A.b t (π m) = m := by
  obtain ⟨π,inv,act⟩ := Single.swaps (Dual.law c s) s h.1 h.2
  refine ⟨π,⟨fun {i j} e => (inv i).symm.trans ((congrArg π e).trans (inv j)),
    fun i => ⟨π i,inv i⟩⟩,?_⟩
  intro m d t
  have b := h.1 (π m) d
  exact ⟨(u s t _).1.mp b,((u s t _).2 b).symm.trans
    ((act _ d).symm.trans (inv m))⟩

theorem rightNeed [Numbered G] (c : Law P q A) (nw : ¬ Grid.Wide P)
    (u : UniformR A) (s : T) (miss : ∀ n, ∃ i, n < i ∧ ¬ Hit A i)
    (cm : HasCM (prod P q A)) : (∀ n, ∃ i, n < i ∧ Hit A i) ∧ Clear P A s := by
  have skip (n : Nat) : ∃ i, n < i ∧ ∀ t j, A.dom t j → A.a t j ≠ i := by
    obtain ⟨i,hi,v⟩ := miss n
    exact ⟨i,hi,fun t j d e => v ⟨t,j,d,e⟩⟩
  have cap := suffixCapacity nw skip cm
  refine ⟨?_,(simplifyRight c nw u s).mp cap⟩
  obtain ⟨r,tail⟩ := Dual.tail c nw u s ((Dual.dualHall P u s).mpr cap)
  intro n
  apply Classical.byContradiction
  intro no
  have limit (t j) (d : A.dom t j) : A.a t j ≤ n :=
    Nat.le_of_not_lt fun gt => no ⟨_,gt,t,j,d,rfl⟩
  exact blocked nw ⟨n,limit⟩ ⟨r,fun t l hl _ => (tail t l hl).2⟩ cm

end Bi
