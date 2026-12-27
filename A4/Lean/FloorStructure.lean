import Floor

namespace Floor
open Layers Compact.F
open Lift (Grp Numbered Lines tag tagInj)
open Compact (F low oldLow up down Tight bottomSmall rank row col)
open Bi (Act prod Law Live nonzeroIff everywhere zeroIff)
open scoped Classical
noncomputable section

variable {G B : Type} [Grp G] {P : Nat → Nat → Prop} {q : Nat → Nat → G} {A : Act G} (o : B)

/- The finite and infinite bottom carriers both admit a map recording the
   bottom coordinate of the last factor. Together with the projection to the
   other carrier this coordinate determines the product, even at the bottom. -/
private def tail : F G B → B
  | bot x => x
  | _ => o

private def last : Lift.S G → Bi.T
  | .bot i m n => (i,m,n)
  | _ => (0,0,0)

private theorem tailMul (x y : F G B) : tail o (mul o P q A x y) = tail o y := by
  cases x <;> cases y <;> first | rfl | simp only [mul]; split <;> rfl

private theorem lastProd (x y : Lift.S G) : last (prod P q A x y) = last y := by
  cases x <;> cases y <;> first | rfl | simp only [prod]; split <;> rfl

omit [Grp G] in
private theorem extUp {x y : F G B} (a : up x = up y) (b : tail o x = tail o y) : x = y := by
  cases x <;> cases y <;> simp [up,tail,Lift.base] at a b ⊢ <;> assumption

omit [Grp G] in
private theorem extDown {x y : Lift.S G} (a : down o x = down o y) (b : last x = last y) : x = y := by
  cases x <;> cases y <;> simp [down,last] at a b ⊢ <;> assumption

theorem assoc (c : Law P q A) (x y z : F G B) :
    mul o P q A (mul o P q A x y) z = mul o P q A x (mul o P q A y z) := by
  apply extUp o
  · simp only [upMul,Bi.assoc c]
  · simp only [tailMul]

theorem assocIff :
    (∀ x y z, mul o P q A (mul o P q A x y) z = mul o P q A x (mul o P q A y z)) ↔ Law P q A := by
  refine ⟨?_,assoc o⟩
  intro h
  apply Bi.assocIff.mp
  intro x y z
  apply extDown o
  · simp only [downMul,h]
  · simp only [lastProd]

theorem sameLevel (A A' : Act G) (x y : F G B) (e : rank x = rank y) :
    mul o P q A x y = mul o P q A' x y := by
  cases x <;> cases y <;> first | rfl | simp [rank] at e

theorem nonInverse (P : Nat → Nat → Prop) (q : Nat → Nat → G) (A : Act G) :
    NonInverse (mul o P q A) :=
  ⟨top 0 0 0, top 0 0 0, top 1 0 0,(by intro e; cases e),⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

private theorem solveR (u v : G) : u * (Grp.inv u * v) = v := by
  rw [← Grp.assoc,Grp.mul_inv,Grp.one_mul]

theorem regular (q : Nat → Nat → G) (A : Act G) (h : Grid.Support P) :
    Regular (mul o P q A) := by
  intro x
  cases x with
  | top i l n => exact ⟨top i l n,rfl⟩
  | bot i => exact ⟨bot i,rfl⟩
  | mid i x l =>
    obtain ⟨j,p⟩ := h.rows l
    obtain ⟨k,t⟩ := h.cols i
    exact ⟨mid j (Grp.inv (x * q l j) * Grp.inv (q k i)) k,
      by simp [mul,p,t,solveR,Grp.inv_mul,Grp.one_mul]⟩

theorem regularIff (c : Law P q A) : Regular (mul o P q A) ↔ Grid.Support P := by
  refine ⟨?_,regular o q A⟩
  intro r
  apply (Bi.regularIff c).mp
  intro x
  obtain ⟨y,h⟩ := r (down o x)
  refine ⟨up y,?_⟩
  apply extDown o
  · rw [downMul,downMul]
    cases y <;> first | exact h | cases x <;> exact h
  · rw [lastProd]

theorem rankBound (x y : F G B) :
    rank (mul o P q A x y) ≤ min (rank x) (rank y) := by
  cases x <;> cases y <;> simp [mul,rank] <;> grind

/-- The numerical ranks label classes even when the top and the middle
    are incomparable. The implication records precisely the missing edge. -/
theorem idealIff (h : Grid.Support P) (c : Law P q A) (x y : F G B) :
    ideal (mul o P q A) y x ↔ rank x ≤ rank y ∧ (rank x = 1 → rank y = 2 → Live A) := by
  constructor
  · intro hx
    constructor
    · rcases hx with rfl|⟨a,rfl⟩|⟨b,rfl⟩|⟨a,b,rfl⟩
      · exact Nat.le_refl _
      · exact Nat.le_trans (rankBound o _ _) (Nat.min_le_right _ _)
      · exact Nat.le_trans (rankBound o _ _) (Nat.min_le_left _ _)
      · have := rankBound (P := P) (q := q) (A := A) o a y
        have := rankBound (P := P) (q := q) (A := A) o (mul o P q A a y) b
        omega
    · intro mx ty
      cases x <;> cases y <;> simp [rank] at mx ty
      apply Classical.byContradiction
      intro dead
      have zd (t m n j) := ((zeroIff h c (t,m,n)).mpr dead).1 j
      have zr (t m n j) := ((zeroIff h c (t,m,n)).mpr dead).2 j
      rcases hx with e|⟨a,e⟩|⟨b,e⟩|⟨a,b,e⟩
      · cases e
      · cases a <;> simp [mul,zr] at e
      · cases b <;> simp [mul,zd] at e
      · cases a <;> cases b <;> simp [mul,zr,zd] at e
  · rintro ⟨le,edge⟩
    right; right; right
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
        obtain ⟨l,r⟩ := (nonzeroIff h c (t,u,n)).mp (everywhere c (edge rfl rfl) _)
        obtain ⟨k,p⟩ := h.rows (A.b (t,u,n) l)
        let s := Grp.one * A.v (t,u,n) l * q (A.b (t,u,n) l) k
        exact ⟨mid i Grp.one l,mid k (Grp.inv s * x) m,
          by simp only [mul,r,p,ite_true,s,solveR]⟩
      | mid j y l =>
        obtain ⟨k,hk⟩ := h.rows l
        obtain ⟨r,hr⟩ := h.cols j
        let s := Grp.one * q r j * y * q l k
        exact ⟨mid i Grp.one r,mid k (Grp.inv s * x) m,
          by simp only [mul,hr,hk,ite_true,s,solveR]⟩

theorem jLeIff (h : Grid.Support P) (c : Law P q A) (x y : F G B) :
    JLe (mul o P q A) x y ↔ rank x ≤ rank y ∧ (rank x = 1 → rank y = 2 → Live A) :=
  ⟨fun f => (idealIff o h c x y).mp (f x (.inl rfl)),
    fun e => Cut.principalLeast (Cut.principal (assoc o c) y) ((idealIff o h c x y).mpr e)⟩

theorem jIff (h : Grid.Support P) (c : Law P q A) (x y : F G B) :
    J (mul o P q A) x y ↔ rank x = rank y := by
  constructor
  · intro e
    unfold J at e
    exact Nat.le_antisymm ((jLeIff o h c x y).mp (fun _ t => e ▸ t)).1
      ((jLeIff o h c y x).mp (fun _ t => e.symm ▸ t)).1
  · intro e
    funext z
    exact propext (by rw [idealIff o h c,idealIff o h c,e])

theorem separate (h : Grid.Support P) (c : Law P q A) (dead : ¬ Live A)
    (i : Nat) (x : G) (l t u v : Nat) :
    ¬ JLe (mul o P q A) (mid i x l) (top t u v) ∧
    ¬ JLe (mul o P q A) (top t u v) (mid i x l) := by
  simp [jLeIff o h c,rank,dead]

end
end Floor
