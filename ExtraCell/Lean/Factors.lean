import Algebra

namespace Bi
open Layers Lift Lift.S
open scoped Classical
noncomputable section

variable {G : Type} [Grp G] {P : Nat → Nat → Prop} {q : Nat → Nat → G} {A B : Act G}

private theorem solveR (u v : G) : u * (Grp.inv u * v) = v := by
  rw [← Grp.assoc,Grp.mul_inv,Grp.one_mul]

abbrev Rees (G : Type) := Option (Nat × G × Nat)

def reesMul (P : Nat → Nat → Prop) (q : Nat → Nat → G) : Rees G → Rees G → Rees G
  | some (i,x,l), some (j,y,m) => if P l j then some (i,x * q l j * y,m) else none
  | _,_ => none

/-- A left translation is forced to act on the first two coordinates.
    No assumption that its value at zero is zero is needed. -/
theorem leftRepresentation (h : Grid.Support P) (F : Rees G → Rees G)
    (tr : ∀ x y, F (reesMul P q x y) = reesMul P q (F x) y) :
    F none = none ∧ ∀ i, (∀ y m, F (some (i,y,m)) = none) ∨
    ∃ a u, ∀ y m, F (some (i,y,m)) = some (a,u * y,m) := by
  obtain ⟨k,p⟩ := h.rows 0
  constructor
  · have e := tr none none
    cases he : F none <;> simp [reesMul,he] at e ⊢
  intro i
  have e (y m) : F (some (i,y,m)) =
      reesMul P q (F (some (i,Grp.one,0))) (some (k,Grp.inv (q 0 k) * y,m)) := by
    simpa only [reesMul.eq_1,p,ite_true,Grp.one_mul,solveR] using
      tr (some (i,Grp.one,0)) (some (k,Grp.inv (q 0 k) * y,m))
  cases f : F (some (i,Grp.one,0)) with
  | none =>
    left
    intro y m
    rw [e,f]
    rfl
  | some z =>
    obtain ⟨j,u,l⟩ := z
    have t := e Grp.one 0
    rw [f] at t
    have eq : l = 0 := by
      by_cases p' : P l k <;> simp [reesMul,p'] at t
      exact t.2
    subst l
    right
    refine ⟨j,u,?_⟩
    intro y m
    rw [e,f]
    simp [reesMul,p,Grp.assoc,solveR]

theorem rightRepresentation (h : Grid.Support P) (F : Rees G → Rees G)
    (tr : ∀ x y, F (reesMul P q x y) = reesMul P q x (F y)) :
    F none = none ∧ ∀ m, (∀ i x, F (some (i,x,m)) = none) ∨
    ∃ b v, ∀ i x, F (some (i,x,m)) = some (i,x * v,b) := by
  obtain ⟨l,p⟩ := h.cols 0
  constructor
  · exact tr none none
  intro m
  have e (i x) : F (some (i,x,m)) =
      reesMul P q (some (i,x * Grp.inv (q l 0),l)) (F (some (0,Grp.one,m))) := by
    simpa only [reesMul.eq_1,p,ite_true,Grp.assoc,Grp.mul_one,Grp.inv_mul] using
      tr (some (i,x * Grp.inv (q l 0),l)) (some (0,Grp.one,m))
  cases f : F (some (0,Grp.one,m)) with
  | none =>
    left
    intro i x
    rw [e,f]
    rfl
  | some z =>
    obtain ⟨j,v,b⟩ := z
    have t := e 0 Grp.one
    rw [f] at t
    have eq : j = 0 := by
      by_cases p' : P l j <;> simp [reesMul,p'] at t
      exact t.1
    subst j
    right
    refine ⟨b,v,?_⟩
    intro i x
    rw [e,f]
    simp [reesMul,p]
    rw [Grp.assoc x,Grp.inv_mul,Grp.mul_one]

private theorem solveL (u v w : G) : u * Grp.inv (v * w) * v * w = u := by
  rw [Grp.assoc _ v w,Grp.assoc,Grp.inv_mul,Grp.mul_one]

private theorem cancelTail {x y z : G} (e : x * z = y * z) : x = y := by
  have h := congrArg (fun t => t * Grp.inv z) e
  simpa only [Grp.assoc,Grp.mul_inv,Grp.mul_one] using h

theorem coordinates (h : Grid.Support P) (c : Law P q A) (live : Live A) :
    Lines (prod P q A) rank row col := by
  have g := graded h c live
  refine makeLines g (unitsOfRegular g (regular q A h)) ?_ ?_ ?_ ?_
  · intro x y e k
    rcases x with ⟨i,t,n⟩|⟨i,x,l⟩|⟨i,t,n⟩ <;> rcases y with ⟨j,s,m⟩|⟨j,y,v⟩|⟨j,s,m⟩ <;>
      simp [rank] at e <;> try exact ⟨rfl,rfl⟩
    by_cases p : P l j <;> simp [prod,p,rank,row,col,base] at k ⊢
  · intro x y e r
    rcases x with ⟨i,t,n⟩|⟨i,x,l⟩|⟨i,t,n⟩ <;> rcases y with ⟨j,s,m⟩|⟨j,y,v⟩|⟨j,s,m⟩ <;>
      simp [rank,row] at e r
    · subst j
      exact .inr ⟨top i s m,rfl⟩
    · subst j
      obtain ⟨k,p⟩ := h.rows l
      exact .inr ⟨mid k (Grp.inv (x * q l k) * y) v,by simp [prod,p,solveR]⟩
    · exact .inr ⟨bot j s m,rfl⟩
  · intro x y e r
    rcases x with ⟨i,t,n⟩|⟨i,x,l⟩|⟨i,t,n⟩ <;> rcases y with ⟨j,s,m⟩|⟨j,y,v⟩|⟨j,s,m⟩ <;>
      simp [rank,col,codeInjective.eq_iff] at e r
    · obtain ⟨rfl,rfl⟩ := r
      exact .inr ⟨top j t n,rfl⟩
    · subst v
      obtain ⟨k,p⟩ := h.cols i
      exact .inr ⟨mid j (y * Grp.inv (q k i * x)) k,by simp [prod,p,solveL]⟩
    · obtain ⟨rfl,rfl,rfl⟩ := r
      exact .inl rfl
  · intro x y e
    rcases x with ⟨i,t,n⟩|⟨i,x,l⟩|⟨i,t,n⟩ <;> rcases y with ⟨j,s,m⟩|⟨j,y,v⟩|⟨j,s,m⟩ <;>
      simp [rank] at e
    · exact ⟨top i s m,rfl,rfl,rfl⟩
    · exact ⟨mid i x v,rfl,rfl,rfl⟩
    · exact ⟨bot j s m,rfl,rfl,rfl⟩

theorem midIdempotentIff (i : Nat) (x : G) (l : Nat) :
    prod P q A (mid i x l) (mid i x l) = mid i x l ↔
      P l i ∧ x = Grp.inv (q l i) := by
  constructor
  · intro t
    by_cases p : P l i
    · simp [prod,p] at t
      have eq : x * q l i = Grp.one := by
        apply cancelTail (z := x)
        rw [t,Grp.one_mul]
      refine ⟨p,?_⟩
      apply cancelTail (z := q l i)
      rw [eq,Grp.inv_mul]
    · simp [prod,p,base] at t
  · rintro ⟨p,rfl⟩
    simp [prod,p,Grp.inv_mul,Grp.one_mul]

/-- Explicit multiplication-preserving bijection onto the full Green H class
at each supported cell, with no assumption of commutativity or finiteness. -/
theorem localGroup (h : Grid.Support P) (c : Law P q A) (live : Live A) (i l : Nat) (p : P l i) :
    ∃ u : G → S G, Function.Injective u ∧
      (∀ x, H (prod P q A) (u Grp.one) x ↔ ∃ g, u g = x) ∧
      u Grp.one = mid i (Grp.inv (q l i)) l ∧
      ∀ g k, prod P q A (u g) (u k) = u (g * k) := by
  let u := fun g => mid i (g * Grp.inv (q l i)) l
  refine ⟨u,?_,?_,?_,?_⟩
  · intro x y e
    exact cancelTail (mid.inj e).2.1
  · intro x
    rw [(coordinates h c live).cell]
    constructor
    · rintro ⟨e,r,s⟩
      cases x with
      | top _ _ _ => simp [u,rank] at e
      | bot _ _ _ => simp [u,rank] at e
      | mid j y v =>
        change i = j at r
        change l = v at s
        subst j v
        exact ⟨y * q l i,by simp [u,Grp.assoc,Grp.mul_inv,Grp.mul_one]⟩
    · rintro ⟨k,rfl⟩
      exact ⟨rfl,rfl,rfl⟩
  · simp [u,Grp.one_mul]
  · intro g k
    simp [u,prod,p,Grp.assoc,Grp.inv_mul,Grp.mul_one]




structure SameData {X : Type} (p s : X → X → X) (rank : X → Nat) : Prop where
  inside : ∀ x y, rank x = rank y → p x y = s x y
  ideals : ideal p = ideal s
  order : ∀ x y, (JLe p x y ↔ rank x ≤ rank y) ∧ (JLe s x y ↔ rank x ≤ rank y)
  green : R p = R s ∧ L p = L s ∧ H p = H s ∧ D p = D s
  factors : ∀ x, HEq (factorOp (ideal p) p x) (factorOp (ideal s) s x)

theorem sameGrid (h : Grid.Support P) (c : Law P q A) (c' : Law P q B)
    (live : Live A) (live' : Live B) : SameData (prod P q A) (prod P q B) rank := by
  have g := graded h c live
  have k := graded h c' live'
  have w := sameLevel (P := P) (q := q) A B
  have z := sameCellsOfEqual w
  exact ⟨w,idealsAgree g k,fun x y => ⟨jLeIff g x y,jLeIff k x y⟩,
    greenAgree g k (unitsOfRegular g (regular q A h))
      (unitsOfRegular k (regular q B h)) z,factorsAgree g k z⟩

theorem classesInfinite (h : Grid.Support P) (c : Law P q A) (live : Live A) (x : S G) :
    ∃ u : Nat → S G, Function.Injective u ∧
      ∀ n, D (prod P q A) x (u n) ∧ J (prod P q A) x (u n) := by
  have lift (u : Nat → S G) (inj : Function.Injective u)
      (e : ∀ n, rank x = rank (u n)) :
      ∃ u : Nat → S G, Function.Injective u ∧
      ∀ n, D (prod P q A) x (u n) ∧ J (prod P q A) x (u n) :=
    ⟨u,inj,fun n => ⟨((coordinates h c live).block _ _).mpr (e n),
      (jIff (graded h c live) _ _).mpr (e n)⟩⟩
  cases x with
  | top i m n => exact lift (fun k => top k 0 0) (fun {_ _} e => (top.inj e).1) (fun _ => rfl)
  | mid _ g _ => exact lift (fun k => mid k g 0) (fun {_ _} e => (mid.inj e).1) (fun _ => rfl)
  | bot i m n => exact lift (fun k => bot k 0 0) (fun {_ _} e => (bot.inj e).1) (fun _ => rfl)

/-- The factor convention adds a zero even at the bottom. -/
def IsFactor {Y : Type} (p : S G → S G → S G) (x : S G)
    (m : Option Y → Option Y → Option Y) : Prop :=
  ∃ f : Option Y → Option (JFiber (ideal p) x), Function.Bijective f ∧ f none = none ∧
    ∀ a b, f (m a b) = factorOp (ideal p) p x (f a) (f b)

omit [Grp G] in
private theorem realize {Y : Type} {p : S G → S G → S G} (g : Graded p rank)
    (x : S G) (m : Option Y → Option Y → Option Y) (u : Y → S G)
    (inj : Function.Injective u) (r : ∀ a, rank (u a) = rank x)
    (sur : ∀ y, rank y = rank x → ∃ a, u a = y)
    (left : ∀ y, m none y = none) (right : ∀ y, m y none = none)
    (mul : ∀ a b, (m (some a) (some b) = none ∧ rank (p (u a) (u b)) ≠ rank x) ∨
      ∃ d, m (some a) (some b) = some d ∧ p (u a) (u b) = u d) :
    IsFactor p x m := by
  let v : Y → JFiber (ideal p) x := fun a => ⟨u a,(jIff g _ _).mpr (r a)⟩
  let f := Option.map v
  refine ⟨f,⟨?_,?_⟩,rfl,?_⟩
  · intro a b e
    cases a <;> cases b <;> simp [f] at e ⊢
    exact inj (congrArg Subtype.val e)
  · rintro (_ | ⟨z,hz⟩)
    · exact ⟨none,rfl⟩
    · obtain ⟨a,k⟩ := sur z ((jIff g _ _).mp hz)
      exact ⟨some a,congrArg some (Subtype.ext k)⟩
  · rintro (_ | a) (_ | b)
    · rw [left]; rfl
    · rw [left]; rfl
    · rw [right]; rfl
    · simp only [f,Option.map_some,factorOp,Option.elim_some,v]
      rcases mul a b with ⟨e,k⟩|⟨d,e,k⟩
      · have t : ideal p (p (u a) (u b)) ≠ ideal p x := fun h => k ((jIff g _ _).mp h)
        rw [e,dite_eq_right t]
        rfl
      · have t := (jIff g (p (u a) (u b)) x).mpr ((congrArg rank k).trans (r d))
        change ideal p (p (u a) (u b)) = ideal p x at t
        rw [e,dite_eq_left t]
        exact congrArg some (Subtype.ext k.symm)




theorem middleFactor (h : Grid.Support P) (c : Law P q A) (live : Live A) (i : Nat)
    (x : G) (l : Nat) :
    IsFactor (prod P q A) (mid i x l) (reesMul P q) := by
  refine realize (graded h c live) _ _ (fun t => mid t.1 t.2.1 t.2.2) ?_ (fun _ => rfl) ?_
    (fun _ => rfl) (fun y => by cases y <;> rfl) ?_
  · rintro ⟨i,x,l⟩ ⟨j,y,m⟩ e
    obtain ⟨rfl,rfl,rfl⟩ := mid.inj e
    rfl
  · intro y hy
    cases y with
    | top _ _ _ => cases hy
    | bot _ _ _ => cases hy
    | mid j y m => exact ⟨(j,y,m),rfl⟩
  · rintro ⟨a,x,b⟩ ⟨d,y,e⟩
    by_cases p : P b d
    · exact .inr ⟨(a,x * q b d * y,e),by simp [reesMul,p],by simp [prod,p]⟩
    · exact .inl ⟨by simp [reesMul,p],by simp [prod,p,rank,base]⟩

def outerMul (op : T → T → T) (x y : Option T) : Option T :=
  x.bind fun a => y.map (op a)

theorem topFactor (h : Grid.Support P) (c : Law P q A) (live : Live A) (i m n : Nat) :
    IsFactor (prod P q A) (top i m n) (outerMul mulT) := by
  refine realize (graded h c live) _ _ (fun t => top t.1 t.2.1 t.2.2) ?_ (fun _ => rfl) ?_
    (fun _ => rfl) (fun y => by cases y <;> rfl) (fun a b => .inr ⟨mulT a b,rfl,rfl⟩)
  · rintro ⟨i,x,l⟩ ⟨j,y,m⟩ e
    obtain ⟨rfl,rfl,rfl⟩ := top.inj e
    rfl
  · intro y hy
    cases y with
    | top j u v => exact ⟨(j,u,v),rfl⟩
    | bot _ _ _ => cases hy
    | mid _ _ _ => cases hy

theorem bottomFactor (h : Grid.Support P) (c : Law P q A) (live : Live A) (i m n : Nat) :
    IsFactor (prod P q A) (bot i m n) (outerMul (fun _ y => y)) := by
  refine realize (graded h c live) _ _ (fun t => bot t.1 t.2.1 t.2.2) ?_ (fun _ => rfl) ?_
    (fun _ => rfl) (fun y => by cases y <;> rfl) (fun _ b => .inr ⟨b,rfl,rfl⟩)
  · rintro ⟨i,x,l⟩ ⟨j,y,m⟩ e
    obtain ⟨rfl,rfl,rfl⟩ := bot.inj e
    rfl
  · intro y hy
    cases y with
    | top _ _ _ => cases hy
    | bot j u v => exact ⟨(j,u,v),rfl⟩
    | mid _ _ _ => cases hy

end
end Bi

