import Design

namespace Bi
open Layers Lift

/-- Allocate disjoint infinite pools of hit indices. In the same allocation
    reserve infinitely many columns of each rich row outside their union. -/
theorem pool {G : Type} {P : Nat → Nat → Prop} {A : Act G}
    (many : ∀ n, ∃ i, n < i ∧ Hit A i) :
    ∃ (C : Nat → Prop) (d : Nat → Nat), (∀ i, C i → Hit A i) ∧
      (∀ m n, ∃ i, n < i ∧ C i ∧ d i = m) ∧
      ∀ l, Grid.Rich P l → ∀ n, ∃ j, n < j ∧ ¬ C j ∧ P l j := by
  classical
  let R := fun p : T => fun i : Nat => p.2.2 < i ∧
    (p.1 = 0 → Hit A i) ∧ (p.1 ≠ 0 → Grid.Rich P p.2.1 → P p.2.1 i)
  have need (p) : Unbd id (R p) := by
    intro n
    by_cases h : p.1 ≠ 0 ∧ Grid.Rich P p.2.1
    · obtain ⟨i,gt,u⟩ := h.2 (max n p.2.2)
      exact ⟨i,Nat.lt_of_le_of_lt (Nat.le_max_left _ _) gt,
        Nat.lt_of_le_of_lt (Nat.le_max_right _ _) gt,fun e => (h.1 e).elim,fun _ _ => u⟩
    obtain ⟨i,gt,u⟩ := many (max n p.2.2)
    exact ⟨i,Nat.lt_of_le_of_lt (Nat.le_max_left _ _) gt,
      Nat.lt_of_le_of_lt (Nat.le_max_right _ _) gt,fun _ => u,
      fun ne rich => (h ⟨ne,rich⟩).elim⟩
  obtain ⟨f,inj,ok⟩ := allocate tn tnInj R need
  let C := fun i => ∃ p : T, p.1 = 0 ∧ f p = i
  let d := fun i => if u : C i then u.choose.2.1 else 0
  refine ⟨C,d,?_,?_,?_⟩
  · rintro _ ⟨p,e,rfl⟩
    exact (ok p).2.1 e
  · intro m n
    let p : T := (0,m,n)
    have c : C (f p) := ⟨p,rfl,rfl⟩
    refine ⟨f p,(ok p).1,c,?_⟩
    unfold d
    rw [dite_eq_left c,inj c.choose_spec.2]
  · intro l h n
    let p : T := (1,l,n)
    refine ⟨f p,(ok p).1,?_,(ok p).2.2 (Nat.succ_ne_zero 0) h⟩
    rintro ⟨q,e,u⟩
    rw [inj u] at e
    cases e

/-- Within each pool pair its members bijectively with all eligible
    tagged columns. The column with unit tag supplies one injection. -/
theorem fillPool {G : Type} [Grp G] [Numbered G] {C : Nat → Prop} {d : Nat → Nat}
    (many : ∀ m n, ∃ i, n < i ∧ C i ∧ d i = m) (Y : Nat → Nat → G → Prop)
    (own : ∀ i, C i → Y (d i) i Grp.one) :
    ∃ (j : Nat → Nat) (y : Nat → G), (∀ i, C i → Y (d i) (j i) (y i)) ∧
      (∀ i k, C i → C k → d i = d k → j i = j k → y i = y k → i = k) ∧
      ∀ m a v, Y m a v → ∃ i, C i ∧ d i = m ∧ j i = a ∧ y i = v := by
  classical
  let X := fun m => {i : Nat // C i ∧ d i = m}
  let Z := fun m => {p : Nat × G // Y m p.1 p.2}
  have bij (m) : ∃ f : X m → Z m, Function.Bijective f := by
    let a : X m → Z m := fun i =>
      ⟨(i.val,Grp.one),Eq.mp (congrArg (fun s => Y s i.val Grp.one) i.property.2)
        (own _ i.property.1)⟩
    have ai : Function.Injective a := by
      intro i k e
      exact Subtype.ext (congrArg Prod.fst (congrArg Subtype.val e))
    let enc := fun z : Z m => code (z.val.1,tag z.val.2)
    have ei : Function.Injective enc := by
      intro p q e
      have u := codeInjective e
      exact Subtype.ext (Prod.ext (Prod.mk.inj u).1 (tagInj (Prod.mk.inj u).2))
    obtain ⟨b,inj,ok⟩ := allocate (num := id) enc ei (fun _ i => C i ∧ d i = m)
      (fun _ => many m)
    let g : Z m → X m := fun z => ⟨b z,ok z⟩
    exact backfill a g ai (fun {_ _} e => inj (congrArg Subtype.val e))
  let B := fun m => (bij m).choose
  let pair : Nat → Nat × G := fun i =>
    if h : C i then (B (d i) ⟨i,h,rfl⟩).val else (0,Grp.one)
  have val (m) (x : X m) : pair x.val = (B m x).val := by
    rcases x with ⟨i,h,e⟩
    subst m
    exact dite_eq_left h
  refine ⟨fun i => (pair i).1,fun i => (pair i).2,?_,?_,?_⟩
  · intro i h
    have e : pair i = _ := val (d i) ⟨i,h,rfl⟩
    change Y (d i) (pair i).1 (pair i).2
    rw [e]
    exact (B (d i) ⟨i,h,rfl⟩).property
  · intro i k u v e a b
    have left : pair i = _ := val (d k) ⟨i,u,e⟩
    have right : pair k = _ := val (d k) ⟨k,v,rfl⟩
    have eq : pair i = pair k := Prod.ext a b
    exact congrArg Subtype.val ((bij (d k)).choose_spec.1
      (Subtype.ext (left.symm.trans (eq.trans right))))
  · intro m a v u
    obtain ⟨x,e⟩ := (bij m).choose_spec.2 ⟨(a,v),u⟩
    have eq : pair x.val = (a,v) := (val m x).trans (congrArg Subtype.val e)
    exact ⟨x.val,x.property.1,x.property.2,congrArg Prod.fst eq,congrArg Prod.snd eq⟩

end Bi
