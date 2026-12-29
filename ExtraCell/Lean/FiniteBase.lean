import Tight

/- The same three-level product as Lift.op, now with an arbitrary pointed
right-zero band. Finiteness is needed for the conservation step in Bridge.
The structural computations adapt Lift's proofs to this carrier. -/
namespace Compact
open Layers
open Lift (Grp Numbered tag tagInj Compat Lines makeLines SameData)
open scoped Classical
noncomputable section

set_option genCtorIdx false in
inductive F (G B : Type) where
  | top : Nat → Nat → Nat → F G B
  | mid : Nat → G → Nat → F G B
  | bot : B → F G B

variable {G B : Type}

def F.ctorIdx (x : F G B) : Nat :=
  F.casesOn x (fun _ _ _ => 0) (fun _ _ _ => 1) (fun _ => 2)

open F

def rank : F G B → Nat
  | top .. => 2
  | mid .. => 1
  | bot .. => 0

def row : F G B → Nat
  | top i _ _ => i
  | mid i _ _ => i
  | bot .. => 0

def col [Numbered B] : F G B → Nat
  | top _ l n => code (l,n)
  | mid _ _ l => l
  | bot r => tag r

def embed [Numbered B] : F G B → Lift.S G
  | top t l n => .top t l n
  | mid i x l => .mid i x l
  | bot r => .bot (tag r) 0 0

theorem denumerable [Numbered B] (cnt : ∃ num : G → Nat, Function.Injective num) :
    Denumerable (F G B) := by
  have h : Function.Injective (embed (G := G) (B := B)) := by
    intro x y e
    cases x <;> cases y <;> simp [embed,tagInj.eq_iff] at e ⊢ <;> exact e
  exact ⟨⟨fun x => Lift.encode cnt.choose (embed x),
    fun {_ _} e => h (Lift.encInj cnt.choose_spec e)⟩,
    ⟨fun n => top n 0 0,fun {_ _} e => (top.inj e).1⟩⟩

def project (a : Nat → Nat) (b : Nat → Nat → Nat) (d : Nat → Nat → Nat → G) : F G B → F G B
  | top t m n => mid (a t) (d t m n) (b m n)
  | mid i x l => mid i x l
  | bot r => bot r

variable [Grp G] {P : Nat → Nat → Prop} {a : Nat → Nat}
  {b : Nat → Nat → Nat} {q : Nat → Nat → G} {d : Nat → Nat → Nat → G}

def mul (o : B) (P : Nat → Nat → Prop) (a : Nat → Nat) (b : Nat → Nat → Nat)
    (q : Nat → Nat → G) (d : Nat → Nat → Nat → G) : F G B → F G B → F G B
  | bot .., bot j => bot j
  | top .., bot j => bot j
  | mid .., bot j => bot j
  | bot .., top .. => bot o
  | bot .., mid .. => bot o
  | top i _ _, top _ m n => top i m n
  | top t l n, mid j y m =>
    if P (b l n) j then mid (a t) (d t l n * q (b l n) j * y) m else bot o
  | mid i x l, top t m n =>
    if P l (a t) then mid i (x * q l (a t) * d t m n) (b m n) else bot o
  | mid i x l, mid j y m => if P l j then mid i (x * q l j * y) m else bot o

variable (o : B)

omit [Grp G] in
private theorem projectIf (t : Prop) [Decidable t] (x y : F G B) :
    project a b d (if t then x else y) =
      if t then project a b d x else project a b d y := by
  by_cases h : t <;> simp [h]

theorem connectionIff :
    (∀ x y, project a b d (mul o P a b q d x y) =
      mul o P a b q d (project a b d x) (project a b d y)) ↔ Compat P a b q d := by
  constructor
  · intro h
    have z (i m n j u v) := h (top i m n) (top j u v)
    have p (m n j) : P (b m n) (a j) := by
      apply Classical.byContradiction
      intro h'
      have t := z 0 m n j 0 0
      simp [mul,project,h'] at t
    refine ⟨p,?_⟩
    intro i m n j u v
    have t := z i m n j u v
    simp [mul,project,p] at t
    exact t.symm
  · intro h x y
    have p := h.1
    have r := h.2
    unfold Grid.Linked at p
    cases x <;> cases y <;>
      simp [mul,projectIf,project.eq_1,project.eq_2,project.eq_3,p,r]

theorem sameLevel (a : Nat → Nat) (b : Nat → Nat → Nat) (d : Nat → Nat → Nat → G)
    (a' : Nat → Nat) (b' : Nat → Nat → Nat) (d' : Nat → Nat → Nat → G) (x y : F G B)
    (e : rank x = rank y) : mul o P a b q d x y = mul o P a' b' q d' x y := by
  cases x <;> cases y <;> first | rfl | simp [rank] at e

theorem nonInverse (P : Nat → Nat → Prop) (a : Nat → Nat) (b : Nat → Nat → Nat)
    (q : Nat → Nat → G) (d : Nat → Nat → Nat → G) : NonInverse (mul o P a b q d) :=
  ⟨top 0 0 0, top 0 0 0, top 1 0 0,(by intro e; cases e),⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

private theorem cancelTail {x y z : G} (e : x * z = y * z) : x = y := by
  have h := congrArg (fun t => t * Grp.inv z) e
  simpa only [Grp.assoc,Grp.mul_inv,Grp.mul_one] using h

private theorem opIfLeft (t : Prop) [Decidable t] (x y z : F G B) :
    mul o P a b q d (if t then x else y) z =
      if t then mul o P a b q d x z else mul o P a b q d y z := by
  by_cases h : t <;> simp [h]

private theorem opIfRight (t : Prop) [Decidable t] (x y z : F G B) :
    mul o P a b q d x (if t then y else z) =
      if t then mul o P a b q d x y else mul o P a b q d x z := by
  by_cases h : t <;> simp [h]

theorem assoc (c : Compat P a b q d) (x y z : F G B) :
    mul o P a b q d (mul o P a b q d x y) z = mul o P a b q d x (mul o P a b q d y z) := by
  have p := c.linked
  unfold Grid.Linked at p
  have r (w : G) (i m n j u v : Nat) :
      w * d i m n * q (b m n) (a j) * d j u v = w * d i u v := by
    rw [Grp.assoc w _ _,Grp.assoc w _ _,c.rect]
  cases x <;> cases y <;> cases z <;>
    simp [mul.eq_1,mul.eq_2,mul.eq_3,mul.eq_4,mul.eq_5,mul.eq_6,mul.eq_7,mul.eq_8,mul.eq_9,
      opIfRight o,opIfLeft o,p,← Grp.assoc,c.rect,r] <;> grind

theorem assocIff (h : Grid.Support P) :
    (∀ x y z, mul o P a b q d (mul o P a b q d x y) z =
      mul o P a b q d x (mul o P a b q d y z)) ↔ Compat P a b q d := by
  refine ⟨?_,assoc o⟩
  intro w
  have t (i m n j u v) :
      P (b m n) (a j) ∧ d i m n * q (b m n) (a j) * d j u v = d i u v := by
    obtain ⟨k,p⟩ := h.rows (b u v)
    have s := w (top i m n) (top j u v) (mid k Grp.one 0)
    by_cases l : P (b m n) (a j)
    · refine ⟨l,?_⟩
      simp [mul,p,l,Grp.mul_one,← Grp.assoc] at s
      exact cancelTail s.symm
    · simp [mul,p,l] at s
  exact ⟨fun m n j => (t 0 m n j 0 0).1, fun i m n j u v => (t i m n j u v).2⟩

private theorem solveR (u v : G) : u * (Grp.inv u * v) = v := by
  rw [← Grp.assoc,Grp.mul_inv,Grp.one_mul]

private theorem solveL (u v w : G) : u * Grp.inv (v * w) * v * w = u := by
  rw [Grp.assoc _ v w,Grp.assoc,Grp.inv_mul,Grp.mul_one]

theorem regular (a : Nat → Nat) (b : Nat → Nat → Nat)
    (q : Nat → Nat → G) (d : Nat → Nat → Nat → G) (h : Grid.Support P) :
    Regular (mul o P a b q d) := by
  intro x
  cases x with
  | top i l n => exact ⟨top i l n,rfl⟩
  | bot i => exact ⟨bot i,rfl⟩
  | mid i x l =>
    obtain ⟨j,p⟩ := h.rows l
    obtain ⟨k,t⟩ := h.cols i
    exact ⟨mid j (Grp.inv (x * q l j) * Grp.inv (q k i)) k,
      by simp [mul,p,t,solveR,Grp.inv_mul,Grp.one_mul]⟩

theorem regularIff : Regular (mul o P a b q d) ↔ Grid.Support P := by
  refine ⟨?_,regular o a b q d⟩
  intro r
  have atCell (i l : Nat) : (∃ k, P k i) ∧ (∃ j, P l j) := by
    obtain ⟨y,h⟩ := r (mid i Grp.one l)
    cases y with
    | bot _ => cases h
    | top t u v =>
      by_cases p : P l (a t)
      · by_cases z : P (b u v) i
        · exact ⟨⟨_,z⟩,⟨_,p⟩⟩
        · simp [mul,p,z] at h
      · simp [mul,p] at h
    | mid j _ k =>
      by_cases p : P l j
      · by_cases z : P k i
        · exact ⟨⟨_,z⟩,⟨_,p⟩⟩
        · simp [mul,p,z] at h
      · simp [mul,p] at h
  exact ⟨fun i => (atCell i 0).1,fun l => (atCell 0 l).2⟩

theorem graded (h : Grid.Support P) (c : Compat P a b q d) :
    Graded (mul o P a b q d) rank := by
  refine ⟨assoc o c,?_,?_⟩
  · intro x y
    cases x <;> cases y <;> simp [mul,rank] <;> grind
  · intro x y le
    cases x with
    | bot i =>
      exact ⟨bot o, bot i, by cases y <;> rfl⟩
    | top t m n =>
      cases y <;> simp [rank] at le
      exact ⟨top t m n,top t m n,rfl⟩
    | mid i x m =>
      cases y with
      | bot _ => simp [rank] at le
      | top t u n =>
        let s := Grp.one * q (b u n) (a t) * d t u n * q (b u n) (a t)
        exact ⟨mid i Grp.one (b u n),mid (a t) (Grp.inv s * x) m,
          by simp only [mul,c.linked u n t,ite_true,s,solveR]⟩
      | mid j y l =>
        obtain ⟨k,hk⟩ := h.rows l
        obtain ⟨r,hr⟩ := h.cols j
        let s := Grp.one * q r j * y * q l k
        exact ⟨mid i Grp.one r,mid k (Grp.inv s * x) m,
          by simp only [mul,hr,hk,ite_true,s,solveR]⟩

theorem coordinates [Numbered B] (h : Grid.Support P) (c : Compat P a b q d) :
    Lines (mul o P a b q d) rank row col := by
  have g := graded o h c
  refine makeLines g (unitsOfRegular g (regular o a b q d h)) ?_ ?_ ?_ ?_
  · intro x y e k
    rcases x with ⟨i,t,n⟩|⟨i,x,l⟩|⟨i⟩ <;> rcases y with ⟨j,s,m⟩|⟨j,y,v⟩|⟨j⟩ <;>
      simp [rank] at e <;> try exact ⟨rfl,rfl⟩
    by_cases p : P l j <;> simp [mul,p,rank,row,col] at k ⊢
  · intro x y e r
    rcases x with ⟨i,t,n⟩|⟨i,x,l⟩|⟨i⟩ <;> rcases y with ⟨j,s,m⟩|⟨j,y,v⟩|⟨j⟩ <;>
      simp [rank,row] at e r
    · subst j
      exact .inr ⟨top i s m,rfl⟩
    · subst j
      obtain ⟨k,p⟩ := h.rows l
      exact .inr ⟨mid k (Grp.inv (x * q l k) * y) v,by simp [mul,p,solveR]⟩
    · exact .inr ⟨bot j,rfl⟩
  · intro x y e r
    rcases x with ⟨i,t,n⟩|⟨i,x,l⟩|⟨i⟩ <;> rcases y with ⟨j,s,m⟩|⟨j,y,v⟩|⟨j⟩ <;>
      simp [rank,col,codeInjective.eq_iff,tagInj.eq_iff] at e r
    · obtain ⟨rfl,rfl⟩ := r
      exact .inr ⟨top j t n,rfl⟩
    · subst v
      obtain ⟨k,p⟩ := h.cols i
      exact .inr ⟨mid j (y * Grp.inv (q k i * x)) k,by simp [mul,p,solveL]⟩
    · obtain rfl := r
      exact .inl rfl
  · intro x y e
    rcases x with ⟨i,t,n⟩|⟨i,x,l⟩|⟨i⟩ <;> rcases y with ⟨j,s,m⟩|⟨j,y,v⟩|⟨j⟩ <;>
      simp [rank] at e
    · exact ⟨top i s m,rfl,rfl,rfl⟩
    · exact ⟨mid i x v,rfl,rfl,rfl⟩
    · exact ⟨bot j,rfl,rfl,rfl⟩

theorem midIdempotentIff (i : Nat) (x : G) (l : Nat) :
    mul o P a b q d (mid i x l) (mid i x l) = mid i x l ↔
      P l i ∧ x = Grp.inv (q l i) := by
  constructor
  · intro t
    by_cases p : P l i
    · simp [mul,p] at t
      have eq : x * q l i = Grp.one := by
        apply cancelTail (z := x)
        rw [t,Grp.one_mul]
      refine ⟨p,?_⟩
      apply cancelTail (z := q l i)
      rw [eq,Grp.inv_mul]
    · simp [mul,p] at t
  · rintro ⟨p,rfl⟩
    simp [mul,p,Grp.inv_mul,Grp.one_mul]

/-- Explicit multiplication-preserving bijection onto the full Green H class
at each supported cell, with no assumption of commutativity or finiteness. -/
theorem localGroup [Numbered B] (h : Grid.Support P) (c : Compat P a b q d) (i l : Nat) (p : P l i) :
    ∃ u : G → F G B, Function.Injective u ∧
      (∀ x, H (mul o P a b q d) (u Grp.one) x ↔ ∃ g, u g = x) ∧
      u Grp.one = mid i (Grp.inv (q l i)) l ∧
      ∀ g k, mul o P a b q d (u g) (u k) = u (g * k) := by
  let u : G → F G B := fun g => mid i (g * Grp.inv (q l i)) l
  refine ⟨u,?_,?_,?_,?_⟩
  · intro x y e
    exact cancelTail (mid.inj e).2.1
  · intro x
    rw [(coordinates o h c).cell]
    constructor
    · rintro ⟨e,r,s⟩
      cases x with
      | top _ _ _ => simp [u,rank] at e
      | bot _ => simp [u,rank] at e
      | mid j y v =>
        change i = j at r
        change l = v at s
        subst j v
        exact ⟨y * q l i,by simp [u,Grp.assoc,Grp.mul_inv,Grp.mul_one]⟩
    · rintro ⟨k,rfl⟩
      exact ⟨rfl,rfl,rfl⟩
  · simp [u,Grp.one_mul]
  · intro g k
    simp [u,mul,p,Grp.assoc,Grp.inv_mul,Grp.mul_one]

theorem sameGrid {a' b' d'} (h : Grid.Support P) (c : Compat P a b q d)
    (c' : Compat P a' b' q d') : SameData (mul o P a b q d) (mul o P a' b' q d') rank := by
  have g := graded o h c
  have k := graded o h c'
  have w := sameLevel o (P := P) (q := q) a b d a' b' d'
  have z := sameCellsOfEqual w
  exact ⟨w,idealsAgree g k,fun x y => ⟨jLeIff g x y,jLeIff k x y⟩,
    greenAgree g k (unitsOfRegular g (regular o a b q d h))
      (unitsOfRegular k (regular o a' b' q d' h)) z,factorsAgree g k z⟩

end
end Compact
