import Action

namespace Bi
open Layers Lift Lift.S
open scoped Classical
noncomputable section

variable {G : Type} [Grp G] {P : Nat → Nat → Prop} {q : Nat → Nat → G} {A : Act G}

private theorem ifLeft (t : Prop) [Decidable t] (x y z : S G) :
    prod P q A (if t then x else y) z =
      if t then prod P q A x z else prod P q A y z := by
  by_cases h : t <;> simp [h]

private theorem ifRight (t : Prop) [Decidable t] (x y z : S G) :
    prod P q A x (if t then y else z) =
      if t then prod P q A x y else prod P q A x z := by
  by_cases h : t <;> simp [h]

omit [Grp G] in
private theorem tripleIff (p r : Prop) [Decidable p] [Decidable r] (i j l m : Nat) (x y : G) :
    ((if p then mid i x l else base) = (if r then mid j y m else base)) ↔
      (p ↔ r) ∧ (p → i = j ∧ x = y ∧ l = m) := by
  by_cases u : p <;> by_cases v : r <;> simp [u,v,base]

omit [Grp G] in
private theorem collapse (p r : Prop) [Decidable p] [Decidable r] (x : S G) :
    (if p then (if r then x else base) else base) = if p ∧ r then x else base := by
  by_cases u : p <;> simp [u]

private theorem topBase (i j k) :
    prod P q A (top i j k) base = base := rfl

private theorem baseTop (i j k) :
    prod P q A base (top i j k) = base := rfl

private theorem midBase (i x l) :
    prod P q A (mid i x l) base = base := rfl

private theorem baseMid (i x l) :
    prod P q A base (mid i x l) = base := rfl

private theorem topLeftIff (t s : T) (j : Nat) (y : G) (m : Nat) :
    (prod P q A (prod P q A (top t.1 t.2.1 t.2.2) (top s.1 s.2.1 s.2.2)) (mid j y m) =
       prod P q A (top t.1 t.2.1 t.2.2) (prod P q A (top s.1 s.2.1 s.2.2) (mid j y m))) ↔
    (A.dom (mulT t s) j ↔ A.dom s j ∧ A.dom t (A.a s j)) ∧
    (A.dom (mulT t s) j → A.a (mulT t s) j = A.a t (A.a s j) ∧
      A.u (mulT t s) j * y = A.u t (A.a s j) * A.u s j * y) := by
  simp only [prod.eq_6,prod.eq_7,ifRight,topBase,collapse,tripleIff,← Grp.assoc,mulT,eq_self,and_true]

private theorem topRightIff (t s : T) (i : Nat) (x : G) (l : Nat) :
    (prod P q A (mid i x l) (prod P q A (top t.1 t.2.1 t.2.2) (top s.1 s.2.1 s.2.2)) =
       prod P q A (prod P q A (mid i x l) (top t.1 t.2.1 t.2.2)) (top s.1 s.2.1 s.2.2)) ↔
    (A.ran (mulT t s) l ↔ A.ran t l ∧ A.ran s (A.b t l)) ∧
    (A.ran (mulT t s) l → x * A.v (mulT t s) l = x * (A.v t l * A.v s (A.b t l)) ∧
      A.b (mulT t s) l = A.b s (A.b t l)) := by
  simp only [prod.eq_6,prod.eq_8,ifLeft,baseTop,collapse,tripleIff,Grp.assoc,mulT,eq_self,true_and]

private theorem linkedIff (t : T) (i : Nat) (x : G) (l j : Nat) (y : G) (m : Nat) :
    (prod P q A (mid i x l) (prod P q A (top t.1 t.2.1 t.2.2) (mid j y m)) =
       prod P q A (prod P q A (mid i x l) (top t.1 t.2.1 t.2.2)) (mid j y m)) ↔
    ((A.dom t j ∧ P l (A.a t j)) ↔ A.ran t l ∧ P (A.b t l) j) ∧
    (A.dom t j ∧ P l (A.a t j) →
      x * (q l (A.a t j) * A.u t j) * y = x * (A.v t l * q (A.b t l) j) * y) := by
  simp only [prod.eq_7,prod.eq_8,prod.eq_9,ifLeft,ifRight,baseMid,midBase,collapse,tripleIff,Grp.assoc,eq_self,true_and,and_true]

theorem assoc (c : Law P q A) (x y z : S G) :
    prod P q A (prod P q A x y) z = prod P q A x (prod P q A y z) := by
  have lhs (t s j m) (y : G) := (topLeftIff (P := P) (q := q) (A := A) t s j y m).mpr
    ⟨c.ld t s j,fun h => ⟨(c.left t s j h).1,congrArg (fun u => u * y) (c.left t s j h).2⟩⟩
  have rhs (t s i l) (x : G) := (topRightIff (P := P) (q := q) (A := A) t s i x l).mpr
    ⟨c.rd t s l,fun h => ⟨congrArg (fun u => x * u) (c.right t s l h).2,(c.right t s l h).1⟩⟩
  have both (t i l j m) (x y : G) := (linkedIff (P := P) (q := q) (A := A) t i x l j y m).mpr
    ⟨c.link t l j,fun h => congrArg (fun u => x * u * y) (c.label t l j h.1 h.2)⟩
  rcases x with ⟨t,a,b⟩|⟨i,x,l⟩|⟨i,a,b⟩ <;>
    rcases y with ⟨s,d,e⟩|⟨j,y,m⟩|⟨j,d,e⟩ <;>
    rcases z with ⟨u,f,g⟩|⟨k,z,n⟩|⟨k,f,g⟩ <;>
    first | rfl | exact lhs (t,a,b) (s,d,e) k n z | exact (rhs (s,d,e) (u,f,g) i l x).symm
          | exact (both (s,d,e) i l k n x z).symm
          | simp [prod.eq_1,prod.eq_2,prod.eq_3,prod.eq_4,prod.eq_5,prod.eq_6,prod.eq_7,
              prod.eq_8,prod.eq_9,ifLeft,ifRight,base,Grp.assoc] <;> grind only

theorem assocIff :
    (∀ x y z, prod P q A (prod P q A x y) z = prod P q A x (prod P q A y z)) ↔ Law P q A := by
  refine ⟨?_,assoc⟩
  intro f
  have l (t s j) := (topLeftIff (P := P) (q := q) (A := A) t s j Grp.one 0).mp (f _ _ _)
  have r (t s m) := (topRightIff (P := P) (q := q) (A := A) t s 0 Grp.one m).mp (f _ _ _).symm
  have k (t m j) := (linkedIff (P := P) (q := q) (A := A) t 0 Grp.one m j Grp.one 0).mp
    (f _ _ _).symm
  refine ⟨fun t s j => (l t s j).1,?_,fun t s m => (r t s m).1,?_,
    fun t m j => (k t m j).1,?_⟩
  · intro t s j h
    simpa only [Grp.mul_one] using (l t s j).2 h
  · intro t s m h
    simpa only [Grp.one_mul] using ((r t s m).2 h).symm
  · intro t m j d h
    simpa only [Grp.one_mul,Grp.mul_one] using (k t m j).2 ⟨d,h⟩




/-- With no empty rows or columns, the two sides vanish together. -/
theorem nonzeroIff (h : Grid.Support P) (c : Law P q A) (t : T) :
    (∃ j, A.dom t j) ↔ ∃ l, A.ran t l := by
  constructor
  · rintro ⟨j,d⟩
    obtain ⟨l,p⟩ := h.cols (A.a t j)
    exact ⟨l,((c.link t l j).mp ⟨d,p⟩).1⟩
  · rintro ⟨l,r⟩
    obtain ⟨j,p⟩ := h.rows (A.b t l)
    exact ⟨j,((c.link t l j).mpr ⟨r,p⟩).1⟩

theorem everywhere (c : Law P q A) (live : Live A) (t : T) : ∃ j, A.dom t j := by
  obtain ⟨s,j,d⟩ := live
  have w : A.dom (mulT (mulT s t) s) j := d
  have z := ((c.ld _ _ _).mp w).2
  exact ⟨_,((c.ld _ _ _).mp z).1⟩

def ZeroAt (A : Act G) (t : T) : Prop := (∀ j, ¬ A.dom t j) ∧ ∀ l, ¬ A.ran t l

theorem zeroIff (h : Grid.Support P) (c : Law P q A) (t : T) :
    ZeroAt A t ↔ ¬ Live A := by
  constructor
  · intro z l
    obtain ⟨j,u⟩ := everywhere c l t
    exact z.1 j u
  · intro n
    refine ⟨fun j d => n ⟨t,j,d⟩,?_⟩
    intro l r
    exact n ⟨t,(nonzeroIff h c t).mpr ⟨l,r⟩⟩

theorem zeroAll (h : Grid.Support P) (c : Law P q A) (s : T)
    (z : (∀ j, ¬ A.dom s j) ∨ (∀ l, ¬ A.ran s l)) : ∀ t, ZeroAt A t := by
  intro t
  apply (zeroIff h c t).mpr
  intro live
  obtain ⟨j,d⟩ := everywhere c live s
  obtain ⟨l,r⟩ := (nonzeroIff h c s).mp ⟨j,d⟩
  exact z.elim (fun u => u j d) (fun u => u l r)

theorem nonInverse (P : Nat → Nat → Prop) (q : Nat → Nat → G) (A : Act G) :
    NonInverse (prod P q A) :=
  ⟨base,base,bot 1 0 0,(by intro e; cases e),⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem sameLevel (A B : Act G) (x y : S G) (e : rank x = rank y) :
    prod P q A x y = prod P q B x y := by
  cases x <;> cases y <;> first | rfl | simp [rank] at e

private theorem solveM (u v : G) : u * (Grp.inv u * v) = v := by
  rw [← Grp.assoc,Grp.mul_inv,Grp.one_mul]

theorem regular (q : Nat → Nat → G) (A : Act G) (h : Grid.Support P) :
    Regular (prod P q A) := by
  intro x
  cases x with
  | top i l n => exact ⟨top i l n,rfl⟩
  | bot i l n => exact ⟨bot i l n,rfl⟩
  | mid i x l =>
    obtain ⟨j,p⟩ := h.rows l
    obtain ⟨k,t⟩ := h.cols i
    exact ⟨mid j (Grp.inv (x * q l j) * Grp.inv (q k i)) k,
      by simp [prod,p,t,solveM,Grp.inv_mul,Grp.one_mul]⟩

theorem regularIff (c : Law P q A) : Regular (prod P q A) ↔ Grid.Support P := by
  refine ⟨?_,regular q A⟩
  intro r
  have atCell (i l : Nat) : (∃ k, P k i) ∧ (∃ j, P l j) := by
    obtain ⟨y,h⟩ := r (mid i Grp.one l)
    cases y with
    | bot _ _ _ => cases h
    | top t u v =>
      by_cases p : A.ran (t,u,v) l
      · by_cases z : P (A.b (t,u,v) l) i
        · exact ⟨⟨_,z⟩,⟨_,((c.link _ _ _).mpr ⟨p,z⟩).2⟩⟩
        · simp [prod,p,z,base] at h
      · simp [prod,p,base] at h
    | mid j _ k =>
      by_cases p : P l j
      · by_cases z : P k i
        · exact ⟨⟨_,z⟩,⟨_,p⟩⟩
        · simp [prod,p,z,base] at h
      · simp [prod,p,base] at h
  exact ⟨fun i => (atCell i 0).1,fun l => (atCell 0 l).2⟩

theorem rankBound (x y : S G) :
    rank (prod P q A x y) ≤ min (rank x) (rank y) := by
  cases x <;> cases y <;> simp [prod,rank,base] <;> grind

theorem graded (h : Grid.Support P) (c : Law P q A) (live : Live A) :
    Graded (prod P q A) rank := by
  refine ⟨assoc c,rankBound,?_⟩
  intro x y le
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
      obtain ⟨l,r⟩ := (nonzeroIff h c (t,u,n)).mp (everywhere c live _)
      obtain ⟨k,p⟩ := h.rows (A.b (t,u,n) l)
      let s := Grp.one * A.v (t,u,n) l * q (A.b (t,u,n) l) k
      exact ⟨mid i Grp.one l,mid k (Grp.inv s * x) m,
        by simp only [prod,r,p,ite_true,s,solveM]⟩
    | mid j y l =>
      obtain ⟨k,hk⟩ := h.rows l
      obtain ⟨r,hr⟩ := h.cols j
      let s := Grp.one * q r j * y * q l k
      exact ⟨mid i Grp.one r,mid k (Grp.inv s * x) m,
        by simp only [prod,hr,hk,ite_true,s,solveM]⟩

/-- Exactly the collapse case gives two incomparable principal ideals. -/
theorem separate (h : Grid.Support P) (c : Law P q A) (dead : ¬ Live A)
    (i : Nat) (x : G) (l t u v : Nat) :
    ¬ JLe (prod P q A) (mid i x l) (top t u v) ∧
    ¬ JLe (prod P q A) (top t u v) (mid i x l) := by
  have zd (t m n j) := ((zeroIff h c (t,m,n)).mpr dead).1 j
  have zr (t m n j) := ((zeroIff h c (t,m,n)).mpr dead).2 j
  constructor
  · intro f
    rcases f _ (.inl rfl) with e|⟨a,e⟩|⟨b,e⟩|⟨a,b,e⟩
    · cases e
    · cases a <;> simp [prod,zr,base] at e
    · cases b <;> simp [prod,zd,base] at e
    · cases a <;> cases b <;> simp [prod,zr,zd,base] at e
  · intro f
    have low {a b : S G} (e : top t u v = prod P q A a b) :
        2 ≤ min (rank a) (rank b) := by
      have k := rankBound (P := P) (q := q) (A := A) a b
      rw [← e] at k
      exact k
    rcases f _ (.inl rfl) with e|⟨a,e⟩|⟨b,e⟩|⟨a,b,e⟩
    · cases e
    · have := low e
      simp [rank] at this
      omega
    · have := low e
      simp [rank] at this
      omega
    · have k := low e
      have z := rankBound (P := P) (q := q) (A := A) a (mid i x l)
      change rank _ ≤ min (rank a) 1 at z
      omega

theorem gradedIff (h : Grid.Support P) (c : Law P q A) :
    Graded (prod P q A) rank ↔ Live A := by
  refine ⟨?_,graded h c⟩
  intro g
  apply Classical.byContradiction
  intro d
  exact (separate h c d 0 Grp.one 0 0 0 0).1 ((jLeIff g _ _).mpr (Nat.le_succ 1))

end
end Bi

