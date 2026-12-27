import FloorStructure

/- Green classes and principal factors, including the incomparable case.
   The coordinate witnesses adapt Compact's and Bi's computations. -/
namespace Floor
open Layers Compact.F
open Lift (Grp Numbered Lines tag tagInj)
open Compact (F low oldLow up down Tight bottomSmall rank row col)
open Bi (Act prod Law Live nonzeroIff everywhere zeroIff reesMul outerMul mulT)
open scoped Classical
noncomputable section

variable {G B : Type} [Grp G] {P : Nat → Nat → Prop} {q : Nat → Nat → G} {A : Act G} (o : B)

theorem graded (h : Grid.Support P) (c : Law P q A) (live : Live A) :
    Graded (mul o P q A) rank := by
  refine ⟨assoc o c,rankBound o,?_⟩
  intro x y le
  have gen := (idealIff o h c x y).mpr ⟨le,fun _ _ => live⟩
  obtain ⟨v,e⟩ := regular o q A h y
  have f := (assoc o c _ _ _).symm.trans e
  rcases gen with rfl|⟨a,rfl⟩|⟨b,rfl⟩|⟨a,b,rfl⟩
  · exact ⟨mul o P q A x v,mul o P q A v x,by rw [e,f]⟩
  · exact ⟨a,mul o P q A v y,by rw [assoc o c,f]⟩
  · exact ⟨mul o P q A y v,b,by rw [e]⟩
  · exact ⟨a,b,rfl⟩

theorem gradedIff (h : Grid.Support P) (c : Law P q A) :
    Graded (mul o P q A) rank ↔ Live A := by
  refine ⟨?_,graded o h c⟩
  intro g
  exact ((jLeIff o h c (mid 0 Grp.one 0) (top 0 0 0)).mp
    ((Layers.jLeIff g _ _).mpr (Nat.le_succ 1))).2 rfl rfl

theorem sameGrid {A' : Act G} (h : Grid.Support P) (c : Law P q A) (c' : Law P q A')
    (live : Live A) (live' : Live A') :
    Bi.SameData (mul o P q A) (mul o P q A') rank := by
  have g := graded o h c live
  have k := graded o h c' live'
  have w := sameLevel (P := P) (q := q) o A A'
  have z := sameCellsOfEqual w
  exact ⟨w,idealsAgree g k,fun x y => ⟨Layers.jLeIff g x y,Layers.jLeIff k x y⟩,
    greenAgree g k (unitsOfRegular g (regular o q A h))
      (unitsOfRegular k (regular o q A' h)) z,factorsAgree g k z⟩

private theorem rightChain (c : Law P q A) {x y z : F G B}
    (a : rightIdeal (mul o P q A) x y) (b : rightIdeal (mul o P q A) y z) : rightIdeal (mul o P q A) x z := by
  rcases a with rfl|⟨s,rfl⟩
  · exact b
  rcases b with rfl|⟨t,rfl⟩
  · exact .inr ⟨s,rfl⟩
  exact .inr ⟨mul o P q A s t,(assoc o c x s t).symm⟩

private theorem rightInfo {x y : F G B} (a : rightIdeal (mul o P q A) x y) :
    rank y ≤ rank x ∧ (rank x = rank y → row x = row y) := by
  rcases a with rfl|⟨s,rfl⟩
  · exact ⟨Nat.le_refl _,fun _ => rfl⟩
  refine ⟨Nat.le_trans (rankBound o _ _) (Nat.min_le_left _ _),?_⟩
  cases x <;> cases s <;> simp only [mul] <;> (try split) <;> simp [rank,row]

private theorem leftChain (c : Law P q A) {x y z : F G B}
    (a : leftIdeal (mul o P q A) x y) (b : leftIdeal (mul o P q A) y z) : leftIdeal (mul o P q A) x z := by
  rcases a with rfl|⟨s,rfl⟩
  · exact b
  rcases b with rfl|⟨t,rfl⟩
  · exact .inr ⟨s,rfl⟩
  exact .inr ⟨mul o P q A t s,assoc o c t s x⟩

private theorem leftInfo [Numbered B] {x y : F G B} (a : leftIdeal (mul o P q A) x y) :
    rank y ≤ rank x ∧ (rank x = rank y → col x = col y) := by
  rcases a with rfl|⟨s,rfl⟩
  · exact ⟨Nat.le_refl _,fun _ => rfl⟩
  refine ⟨Nat.le_trans (rankBound o _ _) (Nat.min_le_right _ _),?_⟩
  cases x <;> cases s <;> simp only [mul] <;> (try split) <;> simp [rank,col]

private theorem solveR (u v : G) : u * (Grp.inv u * v) = v := by
  rw [← Grp.assoc,Grp.mul_inv,Grp.one_mul]

private theorem solveL (u v w : G) : u * Grp.inv (v * w) * v * w = u := by
  rw [Grp.assoc _ v w,Grp.assoc,Grp.inv_mul,Grp.mul_one]

private theorem cancelTail {x y z : G} (e : x * z = y * z) : x = y := by
  have h := congrArg (fun t => t * Grp.inv z) e
  simpa only [Grp.assoc,Grp.mul_inv,Grp.mul_one] using h


theorem coordinates [Numbered B] (h : Grid.Support P) (c : Law P q A) :
    Lines (mul o P q A) rank row col := by
  have goR : ∀ ⦃x y⦄, rank x = rank y → row x = row y → rightIdeal (mul o P q A) x y := by
    intro x y e r
    rcases x with ⟨i,t,n⟩|⟨i,x,l⟩|⟨i⟩ <;> rcases y with ⟨j,s,m⟩|⟨j,y,v⟩|⟨j⟩ <;>
      simp [rank,row] at e r
    · subst j
      exact .inr ⟨top i s m,rfl⟩
    · subst j
      obtain ⟨k,p⟩ := h.rows l
      exact .inr ⟨mid k (Grp.inv (x * q l k) * y) v,by simp [mul,p,solveR]⟩
    · exact .inr ⟨bot j,rfl⟩
  have goL : ∀ ⦃x y⦄, rank x = rank y → col x = col y → leftIdeal (mul o P q A) x y := by
    intro x y e r
    rcases x with ⟨i,t,n⟩|⟨i,x,l⟩|⟨i⟩ <;> rcases y with ⟨j,s,m⟩|⟨j,y,v⟩|⟨j⟩ <;>
      simp [rank,col,codeInjective.eq_iff,tagInj.eq_iff] at e r
    · obtain ⟨rfl,rfl⟩ := r
      exact .inr ⟨top j t n,rfl⟩
    · subst v
      obtain ⟨k,p⟩ := h.cols i
      exact .inr ⟨mid j (y * Grp.inv (q k i * x)) k,by simp [mul,p,solveL]⟩
    · obtain rfl := r
      exact .inl rfl
  have rr (x y) : R (mul o P q A) x y ↔ rank x = rank y ∧ row x = row y := by
    constructor
    · intro e
      unfold R at e
      have f := rightInfo o (x := x) (y := y) (P := P) (q := q) (A := A) (by rw [e]; exact .inl rfl)
      have g := rightInfo o (x := y) (y := x) (P := P) (q := q) (A := A) (by rw [← e]; exact .inl rfl)
      have k := Nat.le_antisymm g.1 f.1
      exact ⟨k,f.2 k⟩
    · rintro ⟨e,r⟩
      funext z
      exact propext ⟨rightChain o c (goR e.symm r.symm),rightChain o c (goR e r)⟩
  have ll (x y) : L (mul o P q A) x y ↔ rank x = rank y ∧ col x = col y := by
    constructor
    · intro e
      unfold L at e
      have f := leftInfo o (x := x) (y := y) (P := P) (q := q) (A := A) (by rw [e]; exact .inl rfl)
      have g := leftInfo o (x := y) (y := x) (P := P) (q := q) (A := A) (by rw [← e]; exact .inl rfl)
      have k := Nat.le_antisymm g.1 f.1
      exact ⟨k,f.2 k⟩
    · rintro ⟨e,r⟩
      funext z
      exact propext ⟨leftChain o c (goL e.symm r.symm),leftChain o c (goL e r)⟩

  refine ⟨rr,ll,?_,?_⟩
  · intro x y
    unfold H
    rw [rr,ll]
    exact ⟨fun v => ⟨v.1.1,v.1.2,v.2.2⟩,fun v => ⟨⟨v.1,v.2.1⟩,⟨v.1,v.2.2⟩⟩⟩
  · intro x y
    constructor
    · rintro ⟨z,r,l⟩
      exact ((rr x z).mp r).1.trans ((ll z y).mp l).1
    · intro e
      have reach : ∃ z : F G B, rank z = rank x ∧ row z = row x ∧ col z = col y := by
        rcases x with ⟨i,t,n⟩|⟨i,x,l⟩|⟨i⟩ <;> rcases y with ⟨j,s,m⟩|⟨j,y,v⟩|⟨j⟩ <;>
          simp [rank] at e
        · exact ⟨top i s m,rfl,rfl,rfl⟩
        · exact ⟨mid i x v,rfl,rfl,rfl⟩
        · exact ⟨bot j,rfl,rfl,rfl⟩
      obtain ⟨z,hz,rz,cz⟩ := reach
      exact ⟨z,(rr x z).mpr ⟨hz.symm,rz.symm⟩,(ll z y).mpr ⟨hz.trans e,cz⟩⟩

theorem midIdempotentIff (i : Nat) (x : G) (l : Nat) :
    mul o P q A (mid i x l) (mid i x l) = mid i x l ↔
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
theorem localGroup [Numbered B] (h : Grid.Support P) (c : Law P q A) (i l : Nat) (p : P l i) :
    ∃ u : G → F G B, Function.Injective u ∧
      (∀ x, H (mul o P q A) (u Grp.one) x ↔ ∃ g, u g = x) ∧
      u Grp.one = mid i (Grp.inv (q l i)) l ∧
      ∀ g k, mul o P q A (u g) (u k) = u (g * k) := by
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

/-- The factor convention adds a zero even at the bottom. -/
def IsFactor {Y : Type} (p : F G B → F G B → F G B) (x : F G B)
    (m : Option Y → Option Y → Option Y) : Prop :=
  ∃ f : Option Y → Option (JFiber (ideal p) x), Function.Bijective f ∧ f none = none ∧
    ∀ a b, f (m a b) = factorOp (ideal p) p x (f a) (f b)

omit [Grp G] in
private theorem realize {Y : Type} {p : F G B → F G B → F G B} (g : ∀ x y, J p x y ↔ rank x = rank y)
    (x : F G B) (m : Option Y → Option Y → Option Y) (u : Y → F G B)
    (inj : Function.Injective u) (r : ∀ a, rank (u a) = rank x)
    (sur : ∀ y, rank y = rank x → ∃ a, u a = y)
    (left : ∀ y, m none y = none) (right : ∀ y, m y none = none)
    (mul : ∀ a b, (m (some a) (some b) = none ∧ rank (p (u a) (u b)) ≠ rank x) ∨
      ∃ d, m (some a) (some b) = some d ∧ p (u a) (u b) = u d) :
    IsFactor p x m := by
  let v : Y → JFiber (ideal p) x := fun a => ⟨u a,(g _ _).mpr (r a)⟩
  let f := Option.map v
  refine ⟨f,⟨?_,?_⟩,rfl,?_⟩
  · intro a b e
    cases a <;> cases b <;> simp [f] at e ⊢
    exact inj (congrArg Subtype.val e)
  · rintro (_ | ⟨z,hz⟩)
    · exact ⟨none,rfl⟩
    · obtain ⟨a,k⟩ := sur z ((g _ _).mp hz)
      exact ⟨some a,congrArg some (Subtype.ext k)⟩
  · rintro (_ | a) (_ | b)
    · rw [left]; rfl
    · rw [left]; rfl
    · rw [right]; rfl
    · simp only [f,Option.map_some,factorOp,Option.elim_some,v]
      rcases mul a b with ⟨e,k⟩|⟨d,e,k⟩
      · have t : ideal p (p (u a) (u b)) ≠ ideal p x := fun h => k ((g _ _).mp h)
        rw [e,dite_eq_right t]
        rfl
      · have t := (g (p (u a) (u b)) x).mpr ((congrArg rank k).trans (r d))
        change ideal p (p (u a) (u b)) = ideal p x at t
        rw [e,dite_eq_left t]
        exact congrArg some (Subtype.ext k.symm)




theorem middleFactor (h : Grid.Support P) (c : Law P q A) (i : Nat)
    (x : G) (l : Nat) :
    IsFactor (mul o P q A) (mid i x l) (reesMul P q) := by
  refine realize (jIff o h c) _ _ (fun t => mid t.1 t.2.1 t.2.2) ?_ (fun _ => rfl) ?_
    (fun _ => rfl) (fun y => by cases y <;> rfl) ?_
  · rintro ⟨i,x,l⟩ ⟨j,y,m⟩ e
    obtain ⟨rfl,rfl,rfl⟩ := mid.inj e
    rfl
  · intro y hy
    cases y with
    | top _ _ _ => cases hy
    | bot _ => cases hy
    | mid j y m => exact ⟨(j,y,m),rfl⟩
  · rintro ⟨a,x,b⟩ ⟨d,y,e⟩
    by_cases p : P b d
    · exact .inr ⟨(a,x * q b d * y,e),by simp [reesMul,p],by simp [mul,p]⟩
    · exact .inl ⟨by simp [reesMul,p],by simp [mul,p,rank]⟩

def outerMul (op : T → T → T) (x y : Option T) : Option T :=
  x.bind fun a => y.map (op a)

theorem topFactor (h : Grid.Support P) (c : Law P q A) (i m n : Nat) :
    IsFactor (mul o P q A) (top i m n) (outerMul mulT) := by
  refine realize (jIff o h c) _ _ (fun t => top t.1 t.2.1 t.2.2) ?_ (fun _ => rfl) ?_
    (fun _ => rfl) (fun y => by cases y <;> rfl) (fun a b => .inr ⟨mulT a b,rfl,rfl⟩)
  · rintro ⟨i,x,l⟩ ⟨j,y,m⟩ e
    obtain ⟨rfl,rfl,rfl⟩ := top.inj e
    rfl
  · intro y hy
    cases y with
    | top j u v => exact ⟨(j,u,v),rfl⟩
    | bot _ => cases hy
    | mid _ _ _ => cases hy


def bottomWithZero (x y : Option B) : Option B := x.bind fun _ => y

theorem bottomFactor (h : Grid.Support P) (c : Law P q A) (r : B) :
    IsFactor (mul o P q A) (bot r) (bottomWithZero (B := B)) := by
  refine realize (jIff o h c) _ _ bot (fun {_ _} e => bot.inj e) (fun _ => rfl) ?_
    (fun _ => rfl) (fun y => by cases y <;> rfl) (fun _ b => .inr ⟨b,rfl,rfl⟩)
  intro y hy
  cases y with
  | top _ _ _ => cases hy
  | bot j => exact ⟨j,rfl⟩
  | mid _ _ _ => cases hy

end
end Floor
