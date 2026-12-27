import Model

/-!
In a group-labelled grid the two Green coordinates need not determine
an element. The assertions below derive the coordinates from the actual
one-sided ideals, without assuming that every cell contains an idempotent.
-/

namespace Lift
open Layers

structure Lines {X : Type} (op : X → X → X) (rank row col : X → Nat) : Prop where
  right : ∀ x y, R op x y ↔ rank x = rank y ∧ row x = row y
  left : ∀ x y, L op x y ↔ rank x = rank y ∧ col x = col y
  cell : ∀ x y, H op x y ↔ rank x = rank y ∧ row x = row y ∧ col x = col y
  block : ∀ x y, D op x y ↔ rank x = rank y

theorem makeLines {X : Type} {op : X → X → X} {rank row col : X → Nat}
    (g : Graded op rank) (u : LocalUnits op rank)
    (project : ∀ x y, rank x = rank y → rank (op x y) = rank x →
      row (op x y) = row x ∧ col (op x y) = col y)
    (goR : ∀ ⦃x y⦄, rank x = rank y → row x = row y → rightIdeal op x y)
    (goL : ∀ ⦃x y⦄, rank x = rank y → col x = col y → leftIdeal op x y)
    (reach : ∀ x y, rank x = rank y → ∃ z, rank z = rank x ∧ row z = row x ∧
      col z = col y) : Lines op rank row col := by
  have rr (x y) : R op x y ↔ rank x = rank y ∧ row x = row y := by
    constructor
    · intro h
      obtain ⟨e,⟨b,hb,k⟩,_⟩ := (rIff g u x y).mp h
      have t := (project x b hb.symm ((congrArg rank k).trans e.symm)).1
      exact ⟨e,t.symm.trans (congrArg row k)⟩
    · rintro ⟨e,r⟩
      funext z
      exact propext ⟨rightTrans g (goR e.symm r.symm),rightTrans g (goR e r)⟩
  have ll (x y) : L op x y ↔ rank x = rank y ∧ col x = col y := by
    constructor
    · intro h
      obtain ⟨e,⟨a,ha,k⟩,_⟩ := (lIff g u x y).mp h
      have t := (project a x ha (by rw [k,ha,e])).2
      exact ⟨e,t.symm.trans (congrArg col k)⟩
    · rintro ⟨e,c⟩
      funext z
      exact propext ⟨leftTrans g (goL e.symm c.symm),leftTrans g (goL e c)⟩
  refine ⟨rr,ll,?_,?_⟩
  · intro x y
    unfold H
    rw [rr,ll]
    exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,⟨h.1,h.2.2⟩⟩⟩
  · intro x y
    constructor
    · rintro ⟨z,r,l⟩
      exact ((rr x z).mp r).1.trans ((ll z y).mp l).1
    · intro e
      obtain ⟨z,hz,rz,cz⟩ := reach x y e
      exact ⟨z,(rr x z).mpr ⟨hz.symm,rz.symm⟩,(ll z y).mpr ⟨hz.trans e,cz⟩⟩

open S
open scoped Classical
noncomputable section

variable {G : Type} [Grp G] {P : Nat → Nat → Prop} {a : Nat → Nat}
  {b : Nat → Nat → Nat} {q : Nat → Nat → G} {d : Nat → Nat → Nat → G}

def row : S G → Nat
  | top i _ _ => i
  | mid i _ _ => i
  | bot .. => 0

def col : S G → Nat
  | top _ l n => code (l,n)
  | mid _ _ l => l
  | bot i l n => code (i,code (l,n))

/-- A nonzero homomorphism, written as a function into triples. The image
coordinates are initially allowed to depend on all three arguments. -/
def Hom (P : Nat → Nat → Prop) (q : Nat → Nat → G)
    (f : Nat → Nat → Nat → Nat × G × Nat) : Prop :=
  ∀ i m n j u v, P (f i m n).2.2 (f j u v).1 ∧
    f i u v = ((f i m n).1,(f i m n).2.1 * q (f i m n).2.2 (f j u v).1 *
      (f j u v).2.1,(f j u v).2.2)

/-- The two numerical coordinates are forced by the top multiplication. -/
theorem homIff (f : Nat → Nat → Nat → Nat × G × Nat) :
    Hom P q f ↔ ∃ a b d, Compat P a b q d ∧ ∀ i m n, f i m n = (a i,d i m n,b m n) := by
  constructor
  · intro h
    let s := fun i => (f i 0 0).1
    let t := fun m n => (f 0 m n).2.2
    let r := fun i m n => (f i m n).2.1
    have e (i m n) : f i m n = (s i,r i m n,t m n) := by
      have ei := congrArg Prod.fst (h i 0 0 0 m n).2
      have en := congrArg (fun p => p.2.2) (h i 0 0 0 m n).2
      exact Prod.ext ei (Prod.ext rfl en)
    refine ⟨s,t,r,⟨fun m n i => (h 0 m n i 0 0).1,?_⟩,e⟩
    intro i m n j u v
    have z := (h i m n j u v).2
    rw [e i m n,e j u v,e i u v] at z
    exact (congrArg (fun p => p.2.1) z).symm
  · rintro ⟨s,t,r,h,e⟩ i m n j u v
    rw [e i m n,e j u v,e i u v]
    exact ⟨h.1 m n j,Prod.ext rfl (Prod.ext (h.2 i m n j u v).symm rfl)⟩


omit [Grp G] in
private theorem projectIf (t : Prop) [Decidable t] (x y : S G) :
    project a b d (if t then x else y) =
      if t then project a b d x else project a b d y := by
  by_cases h : t <;> simp [h]

theorem connectionIff :
    (∀ x y, project a b d (op P a b q d x y) =
      op P a b q d (project a b d x) (project a b d y)) ↔ Compat P a b q d := by
  constructor
  · intro h
    have z (i m n j u v) := h (top i m n) (top j u v)
    have p (m n j) : P (b m n) (a j) := by
      apply Classical.byContradiction
      intro h'
      have t := z 0 m n j 0 0
      simp [op,project,h',base] at t
    refine ⟨p,?_⟩
    intro i m n j u v
    have t := z i m n j u v
    simp [op,project,p] at t
    exact t.symm
  · intro h x y
    have p := h.1
    have r := h.2
    unfold Grid.Linked at p
    cases x <;> cases y <;>
      simp [op,projectIf,project.eq_1,project.eq_2,project.eq_3,p,r,base]

theorem sameLevel (a : Nat → Nat) (b : Nat → Nat → Nat) (d : Nat → Nat → Nat → G)
    (a' : Nat → Nat) (b' : Nat → Nat → Nat) (d' : Nat → Nat → Nat → G) (x y : S G)
    (e : rank x = rank y) : op P a b q d x y = op P a' b' q d' x y := by
  cases x <;> cases y <;> first | rfl | simp [rank] at e

theorem nonInverse (P : Nat → Nat → Prop) (a : Nat → Nat) (b : Nat → Nat → Nat)
    (q : Nat → Nat → G) (d : Nat → Nat → Nat → G) : NonInverse (op P a b q d) :=
  ⟨base,base,bot 1 0 0,(by intro e; cases e),⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩



/-- The rectangular law has no free choice of the top group coordinate. -/
def canonical (a : Nat → Nat) (b : Nat → Nat → Nat) (q : Nat → Nat → G)
    (i m n : Nat) : G := Grp.inv (q (b m n) (a i))

def Flat (a : Nat → Nat) (b : Nat → Nat → Nat) (q : Nat → Nat → G) : Prop :=
  ∀ i m n j u v, q (b m n) (a j) * Grp.inv (q (b u v) (a j)) =
    q (b m n) (a i) * Grp.inv (q (b u v) (a i))

private theorem cancelTail {x y z : G} (e : x * z = y * z) : x = y := by
  have h := congrArg (fun t => t * Grp.inv z) e
  simpa only [Grp.assoc,Grp.mul_inv,Grp.mul_one] using h

theorem compatIff :
    Compat P a b q d ↔ Grid.Linked P a b ∧ Flat a b q ∧ d = canonical a b q := by
  constructor
  · intro c
    have s : d = canonical a b q := by
      funext i m n
      have e := c.rect i m n i m n
      have z : d i m n * q (b m n) (a i) = Grp.one := by
        apply cancelTail (z := d i m n)
        rw [e,Grp.one_mul]
      apply cancelTail (z := q (b m n) (a i))
      rw [z,canonical,Grp.inv_mul]
    refine ⟨c.linked,?_,s⟩
    intro i m n j u v
    have t := c.rect i m n j u v
    rw [s] at t
    unfold canonical at t
    have e := congrArg (fun z => q (b m n) (a i) * z) t
    simpa only [← Grp.assoc,Grp.mul_inv,Grp.one_mul] using e
  · rintro ⟨p,f,rfl⟩
    refine ⟨p,?_⟩
    intro i m n j u v
    unfold canonical
    rw [Grp.assoc,f i m n j u v,← Grp.assoc,Grp.inv_mul,Grp.one_mul]

theorem admitsIff :
    (∃ d, Compat P a b q d) ↔ Grid.Linked P a b ∧ Flat a b q :=
  ⟨fun ⟨_,c⟩ => ⟨c.linked,(compatIff.mp c).2.1⟩,
    fun ⟨p,f⟩ => ⟨canonical a b q,compatIff.mpr ⟨p,f,rfl⟩⟩⟩

/-- Separation is required only on the projected rectangle, with the row
factor on the left. In particular the group need not be abelian. -/
theorem flatIff :
    Flat a b q ↔ ∃ r s : Nat → G, ∀ m n i, q (b m n) (a i) = r (b m n) * s (a i) := by
  constructor
  · intro f
    refine ⟨fun u => q u (a 0) * Grp.inv (q (b 0 0) (a 0)),q (b 0 0),?_⟩
    intro m n i
    change q (b m n) (a i) = q (b m n) (a 0) * Grp.inv (q (b 0 0) (a 0)) * q (b 0 0) (a i)
    rw [← f 0 m n i 0 0,Grp.assoc,Grp.inv_mul,Grp.mul_one]
  · rintro ⟨r,s,e⟩ i m n j u v
    have ratio (x y z : G) :
        x * z * Grp.inv (y * z) = x * Grp.inv y := by
      apply cancelTail (z := y * z)
      rw [Grp.assoc (x * z),Grp.inv_mul,Grp.mul_one,
        ← Grp.assoc (x * Grp.inv y),Grp.assoc x (Grp.inv y),Grp.inv_mul,Grp.mul_one]
    rw [e,e,e,e,ratio,ratio]

theorem flatOfSingleton (q : Nat → Nat → G)
    (h : (∃ t, ∀ i, a i = t) ∨ (∃ l, ∀ m n, b m n = l)) : Flat a b q := by
  intro i m n j u v
  rcases h with ⟨_,h⟩ | ⟨_,h⟩
  · rw [h j,h i]
  · rw [h m n,h u v,Grp.mul_inv,Grp.mul_inv]

theorem crossCompat (k m : Nat) (q : Nat → Nat → G) :
    Compat (Grid.Cross k) (Grid.shift m) Grid.fixed q
      (canonical (Grid.shift m) Grid.fixed q) :=
  compatIff.mpr ⟨fun _ _ _ => .inl rfl,
    flatOfSingleton q (.inr ⟨0,fun _ _ => rfl⟩),rfl⟩

theorem dualCompat (k m : Nat) (q : Nat → Nat → G) :
    Compat (Grid.dual k) Grid.constant (Grid.tailMap m) q
      (canonical Grid.constant (Grid.tailMap m) q) :=
  compatIff.mpr ⟨fun _ _ _ => .inl rfl,
    flatOfSingleton q (.inl ⟨0,fun _ => rfl⟩),rfl⟩

private theorem opIfLeft (t : Prop) [Decidable t] (x y z : S G) :
    op P a b q d (if t then x else y) z =
      if t then op P a b q d x z else op P a b q d y z := by
  by_cases h : t <;> simp [h]

private theorem opIfRight (t : Prop) [Decidable t] (x y z : S G) :
    op P a b q d x (if t then y else z) =
      if t then op P a b q d x y else op P a b q d x z := by
  by_cases h : t <;> simp [h]

theorem assoc (c : Compat P a b q d) (x y z : S G) :
    op P a b q d (op P a b q d x y) z = op P a b q d x (op P a b q d y z) := by
  have p := c.linked
  unfold Grid.Linked at p
  have r (w : G) (i m n j u v : Nat) :
      w * d i m n * q (b m n) (a j) * d j u v = w * d i u v := by
    rw [Grp.assoc w _ _,Grp.assoc w _ _,c.rect]
  cases x <;> cases y <;> cases z <;>
    simp [op.eq_1,op.eq_2,op.eq_3,op.eq_4,op.eq_5,op.eq_6,op.eq_7,op.eq_8,op.eq_9,
      opIfRight,opIfLeft,base,p,← Grp.assoc,c.rect,r] <;> grind

theorem assocIff (h : Grid.Support P) :
    (∀ x y z, op P a b q d (op P a b q d x y) z =
      op P a b q d x (op P a b q d y z)) ↔ Compat P a b q d := by
  refine ⟨?_,assoc⟩
  intro w
  have t (i m n j u v) :
      P (b m n) (a j) ∧ d i m n * q (b m n) (a j) * d j u v = d i u v := by
    obtain ⟨k,p⟩ := h.rows (b u v)
    have s := w (top i m n) (top j u v) (mid k Grp.one 0)
    by_cases l : P (b m n) (a j)
    · refine ⟨l,?_⟩
      simp [op,p,l,Grp.mul_one,← Grp.assoc] at s
      exact cancelTail s.symm
    · simp [op,p,l,base] at s
  exact ⟨fun m n j => (t 0 m n j 0 0).1, fun i m n j u v => (t i m n j u v).2⟩

private theorem solveR (u v : G) : u * (Grp.inv u * v) = v := by
  rw [← Grp.assoc,Grp.mul_inv,Grp.one_mul]

private theorem solveL (u v w : G) : u * Grp.inv (v * w) * v * w = u := by
  rw [Grp.assoc _ v w,Grp.assoc,Grp.inv_mul,Grp.mul_one]

theorem regular (a : Nat → Nat) (b : Nat → Nat → Nat)
    (q : Nat → Nat → G) (d : Nat → Nat → Nat → G) (h : Grid.Support P) :
    Regular (op P a b q d) := by
  intro x
  cases x with
  | top i l n => exact ⟨top i l n,rfl⟩
  | bot i l n => exact ⟨bot i l n,rfl⟩
  | mid i x l =>
    obtain ⟨j,p⟩ := h.rows l
    obtain ⟨k,t⟩ := h.cols i
    exact ⟨mid j (Grp.inv (x * q l j) * Grp.inv (q k i)) k,
      by simp [op,p,t,solveR,Grp.inv_mul,Grp.one_mul]⟩

theorem regularIff : Regular (op P a b q d) ↔ Grid.Support P := by
  refine ⟨?_,regular a b q d⟩
  intro r
  have atCell (i l : Nat) : (∃ k, P k i) ∧ (∃ j, P l j) := by
    obtain ⟨y,h⟩ := r (mid i Grp.one l)
    cases y with
    | bot _ _ _ => cases h
    | top t u v =>
      by_cases p : P l (a t)
      · by_cases z : P (b u v) i
        · exact ⟨⟨_,z⟩,⟨_,p⟩⟩
        · simp [op,p,z,base] at h
      · simp [op,p,base] at h
    | mid j _ k =>
      by_cases p : P l j
      · by_cases z : P k i
        · exact ⟨⟨_,z⟩,⟨_,p⟩⟩
        · simp [op,p,z,base] at h
      · simp [op,p,base] at h
  exact ⟨fun i => (atCell i 0).1,fun l => (atCell 0 l).2⟩

theorem graded (h : Grid.Support P) (c : Compat P a b q d) :
    Graded (op P a b q d) rank := by
  refine ⟨assoc c,?_,?_⟩
  · intro x y
    cases x <;> cases y <;> simp [op,rank,base] <;> grind
  · intro x y le
    cases x with
    | bot i l n =>
      exact ⟨base, bot i l n, by cases y <;> rfl⟩
    | top t m n =>
      cases y <;> simp [rank] at le
      exact ⟨top t m n,top t m n,rfl⟩
    | mid i x m =>
      cases y with
      | bot _ _ _ => simp [rank] at le
      | top t u n =>
        let s := Grp.one * q (b u n) (a t) * d t u n * q (b u n) (a t)
        exact ⟨mid i Grp.one (b u n),mid (a t) (Grp.inv s * x) m,
          by simp only [op,c.linked u n t,ite_true,s,solveR]⟩
      | mid j y l =>
        obtain ⟨k,hk⟩ := h.rows l
        obtain ⟨r,hr⟩ := h.cols j
        let s := Grp.one * q r j * y * q l k
        exact ⟨mid i Grp.one r,mid k (Grp.inv s * x) m,
          by simp only [op,hr,hk,ite_true,s,solveR]⟩

theorem coordinates (h : Grid.Support P) (c : Compat P a b q d) :
    Lines (op P a b q d) rank row col := by
  have g := graded h c
  refine makeLines g (unitsOfRegular g (regular a b q d h)) ?_ ?_ ?_ ?_
  · intro x y e k
    rcases x with ⟨i,t,n⟩|⟨i,x,l⟩|⟨i,t,n⟩ <;> rcases y with ⟨j,s,m⟩|⟨j,y,v⟩|⟨j,s,m⟩ <;>
      simp [rank] at e <;> try exact ⟨rfl,rfl⟩
    by_cases p : P l j <;> simp [op,p,rank,row,col,base] at k ⊢
  · intro x y e r
    rcases x with ⟨i,t,n⟩|⟨i,x,l⟩|⟨i,t,n⟩ <;> rcases y with ⟨j,s,m⟩|⟨j,y,v⟩|⟨j,s,m⟩ <;>
      simp [rank,row] at e r
    · subst j
      exact .inr ⟨top i s m,rfl⟩
    · subst j
      obtain ⟨k,p⟩ := h.rows l
      exact .inr ⟨mid k (Grp.inv (x * q l k) * y) v,by simp [op,p,solveR]⟩
    · exact .inr ⟨bot j s m,rfl⟩
  · intro x y e r
    rcases x with ⟨i,t,n⟩|⟨i,x,l⟩|⟨i,t,n⟩ <;> rcases y with ⟨j,s,m⟩|⟨j,y,v⟩|⟨j,s,m⟩ <;>
      simp [rank,col,codeInjective.eq_iff] at e r
    · obtain ⟨rfl,rfl⟩ := r
      exact .inr ⟨top j t n,rfl⟩
    · subst v
      obtain ⟨k,p⟩ := h.cols i
      exact .inr ⟨mid j (y * Grp.inv (q k i * x)) k,by simp [op,p,solveL]⟩
    · obtain ⟨rfl,rfl,rfl⟩ := r
      exact .inl rfl
  · intro x y e
    rcases x with ⟨i,t,n⟩|⟨i,x,l⟩|⟨i,t,n⟩ <;> rcases y with ⟨j,s,m⟩|⟨j,y,v⟩|⟨j,s,m⟩ <;>
      simp [rank] at e
    · exact ⟨top i s m,rfl,rfl,rfl⟩
    · exact ⟨mid i x v,rfl,rfl,rfl⟩
    · exact ⟨bot j s m,rfl,rfl,rfl⟩

theorem midIdempotentIff (i : Nat) (x : G) (l : Nat) :
    op P a b q d (mid i x l) (mid i x l) = mid i x l ↔
      P l i ∧ x = Grp.inv (q l i) := by
  constructor
  · intro t
    by_cases p : P l i
    · simp [op,p] at t
      have eq : x * q l i = Grp.one := by
        apply cancelTail (z := x)
        rw [t,Grp.one_mul]
      refine ⟨p,?_⟩
      apply cancelTail (z := q l i)
      rw [eq,Grp.inv_mul]
    · simp [op,p,base] at t
  · rintro ⟨p,rfl⟩
    simp [op,p,Grp.inv_mul,Grp.one_mul]

/-- Explicit multiplication-preserving bijection onto the full Green H class
at each supported cell, with no assumption of commutativity or finiteness. -/
theorem localGroup (h : Grid.Support P) (c : Compat P a b q d) (i l : Nat) (p : P l i) :
    ∃ u : G → S G, Function.Injective u ∧
      (∀ x, H (op P a b q d) (u Grp.one) x ↔ ∃ g, u g = x) ∧
      u Grp.one = mid i (Grp.inv (q l i)) l ∧
      ∀ g k, op P a b q d (u g) (u k) = u (g * k) := by
  let u := fun g => mid i (g * Grp.inv (q l i)) l
  refine ⟨u,?_,?_,?_,?_⟩
  · intro x y e
    exact cancelTail (mid.inj e).2.1
  · intro x
    rw [(coordinates h c).cell]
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
    simp [u,op,p,Grp.assoc,Grp.inv_mul,Grp.mul_one]

end
end Lift
