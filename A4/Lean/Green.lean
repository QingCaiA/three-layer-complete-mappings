import Std

/-!
Green relations for a chain of regular blocks.  All ideals below include the
formal identity.  Products may fall strictly below both operands.  In
particular this also accommodates principal factors with internal zero cells.
-/

namespace Layers

universe u
variable {S : Type u} {op alt : S → S → S} {rank : S → Nat}

structure Graded (op : S → S → S) (rank : S → Nat) : Prop where
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  bound : ∀ x y, rank (op x y) ≤ min (rank x) (rank y)
  generate : ∀ x y, rank x ≤ rank y → ∃ a b, op (op a y) b = x

theorem gradedMin
    (assoc : ∀ x y z, op (op x y) z = op x (op y z))
    (level : ∀ x y, rank (op x y) = min (rank x) (rank y))
    (within : ∀ x y, rank x = rank y → ∃ a b, op (op a y) b = x) :
    Graded op rank := by
  refine ⟨assoc, fun x y => Nat.le_of_eq (level x y), ?_⟩
  intro x y h
  obtain ⟨a,b,hab⟩ := within x (op x y) (by rw [level, Nat.min_eq_left h])
  exact ⟨op a x,b,by rw [assoc a x y,hab]⟩

def LocalUnits (op : S → S → S) (rank : S → Nat) : Prop :=
  ∀ x, ∃ a b, rank a = rank x ∧ rank b = rank x ∧ op a x = x ∧ op x b = x

theorem unitsOfRegular (g : Graded op rank)
    (regular : ∀ x, ∃ y, op (op x y) x = x) : LocalUnits op rank := by
  intro x
  obtain ⟨y,hy⟩ := regular x
  have h' := (g.assoc x y x).symm.trans hy
  refine ⟨op x y, op y x, ?_, ?_, hy, h'⟩
  · have b := g.bound (op x y) x
    rw [hy] at b
    have := g.bound x y
    omega
  · have b := g.bound x (op y x)
    rw [h'] at b
    have := g.bound y x
    omega

def ideal (op : S → S → S) (x z : S) : Prop :=
  z = x ∨ (∃ a, z = op a x) ∨ (∃ b, z = op x b) ∨ (∃ a b, z = op (op a x) b)

def JLe (op : S → S → S) (x y : S) : Prop :=
  ∀ z, ideal op x z → ideal op y z

def J (op : S → S → S) (x y : S) : Prop := ideal op x = ideal op y

theorem idealIff (g : Graded op rank) (x z : S) :
    ideal op x z ↔ rank z ≤ rank x := by
  constructor
  · rintro (rfl|⟨a,rfl⟩|⟨b,rfl⟩|⟨a,b,rfl⟩)
    · exact Nat.le_refl _
    · exact Nat.le_trans (g.bound a x) (Nat.min_le_right _ _)
    · exact Nat.le_trans (g.bound x b) (Nat.min_le_left _ _)
    · have := g.bound (op a x) b
      have := g.bound a x
      omega
  · intro h
    obtain ⟨a,b,k⟩ := g.generate z x h
    exact .inr (.inr (.inr ⟨a,b,k.symm⟩))

theorem jLeIff (g : Graded op rank) (x y : S) :
    JLe op x y ↔ rank x ≤ rank y := by
  exact ⟨fun h => (idealIff g y x).mp (h x (.inl rfl)),
    fun h z hz => (idealIff g y z).mpr (Nat.le_trans ((idealIff g x z).mp hz) h)⟩

theorem jIff (g : Graded op rank) (x y : S) :
    J op x y ↔ rank x = rank y := by
  constructor
  · intro h
    unfold J at h
    exact Nat.le_antisymm ((jLeIff g x y).mp (fun _ hz => h ▸ hz))
      ((jLeIff g y x).mp (fun _ hz => h.symm ▸ hz))
  · intro h
    funext z
    exact propext (by rw [idealIff g,idealIff g,h])

theorem idealsAgree (g : Graded op rank) (k : Graded alt rank) :
    ideal op = ideal alt := by
  funext x z
  exact propext ((idealIff g x z).trans (idealIff k x z).symm)

/-- Agreement is required only where a product of elements of one class
stays in that class in at least one of the tables. -/
def SameCells (op alt : S → S → S) (rank : S → Nat) : Prop :=
  ∀ x y, rank x = rank y →
    (rank (op x y) = rank x ∨ rank (alt x y) = rank x) → op x y = alt x y

theorem sameCellsOfEqual
    (h : ∀ x y, rank x = rank y → op x y = alt x y) : SameCells op alt rank :=
  fun x y hxy _ => h x y hxy

theorem cellsSymm (h : SameCells op alt rank) : SameCells alt op rank :=
  fun x y e k => (h x y e k.symm).symm

/-- The class of x indexed by the ideal function I. -/
abbrev JFiber (I : S → S → Prop) (x : S) := {z : S // I z = I x}

/-- The new zero is included even for the least class. -/
noncomputable def factorOp (I : S → S → Prop) (op : S → S → S) (x : S) :
    Option (JFiber I x) → Option (JFiber I x) → Option (JFiber I x) := by
  classical
  exact fun a b => a.elim none fun v => b.elim none fun w =>
    if h : I (op v.val w.val) = I x then some ⟨_,h⟩ else none

theorem factorEq (g : Graded op rank) (h : SameCells op alt rank) (x : S) :
    factorOp (ideal op) op x = factorOp (ideal op) alt x := by
  funext a b
  cases a with
  | none => rfl
  | some v =>
    cases b with
    | none => rfl
    | some w =>
      have hv := (jIff g v.val x).mp v.property
      have hw := (jIff g w.val x).mp w.property
      simp only [factorOp,Option.elim_some]
      by_cases t : rank (op v.val w.val) = rank v.val ∨ rank (alt v.val w.val) = rank v.val
      · rw [h v.val w.val (hv.trans hw.symm) t]
      · have hn : ideal op (op v.val w.val) ≠ ideal op x :=
          fun e => t (.inl (((jIff g _ x).mp e).trans hv.symm))
        have hm : ideal op (alt v.val w.val) ≠ ideal op x :=
          fun e => t (.inr (((jIff g _ x).mp e).trans hv.symm))
        rw [dite_eq_right hn,dite_eq_right hm]

theorem factorsAgree (g : Graded op rank) (k : Graded alt rank)
    (h : SameCells op alt rank) (x : S) :
    HEq (factorOp (ideal op) op x) (factorOp (ideal alt) alt x) := by
  rw [factorEq g h x,idealsAgree g k]

def rightIdeal (op : S → S → S) (x z : S) : Prop := z = x ∨ ∃ b, op x b = z

def leftIdeal (op : S → S → S) (x z : S) : Prop := z = x ∨ ∃ a, op a x = z

def R (op : S → S → S) (x y : S) : Prop := rightIdeal op x = rightIdeal op y

def L (op : S → S → S) (x y : S) : Prop := leftIdeal op x = leftIdeal op y

def H (op : S → S → S) (x y : S) : Prop := R op x y ∧ L op x y

def D (op : S → S → S) (x y : S) : Prop := ∃ z, R op x z ∧ L op z y

theorem rightTrans (g : Graded op rank) {x y z : S}
    (a : rightIdeal op x y) (b : rightIdeal op y z) : rightIdeal op x z := by
  rcases a with rfl|⟨s,rfl⟩
  · exact b
  rcases b with rfl|⟨t,rfl⟩
  · exact .inr ⟨s,rfl⟩
  exact .inr ⟨op s t,(g.assoc x s t).symm⟩

theorem leftTrans (g : Graded op rank) {x y z : S}
    (a : leftIdeal op x y) (b : leftIdeal op y z) : leftIdeal op x z := by
  rcases a with rfl|⟨s,rfl⟩
  · exact b
  rcases b with rfl|⟨t,rfl⟩
  · exact .inr ⟨s,rfl⟩
  exact .inr ⟨op t s,g.assoc t s x⟩

theorem rightLocal (g : Graded op rank) (u : LocalUnits op rank)
    {x y : S} (e : rank x = rank y) (h : rightIdeal op x y) :
    ∃ b, rank b = rank x ∧ op x b = y := by
  obtain ⟨_,b,_,hb,_,eq⟩ := u x
  rcases h with rfl|⟨c,rfl⟩
  · exact ⟨b,hb,eq⟩
  have k : op x (op b c) = op x c := by rw [← g.assoc,eq]
  refine ⟨op b c,?_,k⟩
  have l := g.bound x (op b c)
  rw [k] at l
  have := g.bound b c
  omega

theorem leftLocal (g : Graded op rank) (u : LocalUnits op rank)
    {x y : S} (e : rank x = rank y) (h : leftIdeal op x y) :
    ∃ a, rank a = rank x ∧ op a x = y := by
  obtain ⟨a,_,ha,_,eq,_⟩ := u x
  rcases h with rfl|⟨c,rfl⟩
  · exact ⟨a,ha,eq⟩
  have k : op (op c a) x = op c x := by rw [g.assoc,eq]
  refine ⟨op c a,?_,k⟩
  have l := g.bound (op c a) x
  rw [k] at l
  have := g.bound c a
  omega

theorem rightRank (g : Graded op rank) {x y : S} (h : rightIdeal op x y) :
    rank y ≤ rank x := by
  rcases h with rfl|⟨b,rfl⟩
  · exact Nat.le_refl _
  exact Nat.le_trans (g.bound x b) (Nat.min_le_left _ _)

theorem leftRank (g : Graded op rank) {x y : S} (h : leftIdeal op x y) :
    rank y ≤ rank x := by
  rcases h with rfl|⟨a,rfl⟩
  · exact Nat.le_refl _
  exact Nat.le_trans (g.bound a x) (Nat.min_le_right _ _)

theorem rIff (g : Graded op rank) (u : LocalUnits op rank) (x y : S) :
    R op x y ↔ rank x = rank y ∧
      (∃ b, rank b = rank x ∧ op x b = y) ∧ (∃ b, rank b = rank y ∧ op y b = x) := by
  constructor
  · intro h
    unfold R at h
    have a : rightIdeal op x y := h.symm ▸ (show rightIdeal op y y from .inl rfl)
    have b : rightIdeal op y x := h ▸ (show rightIdeal op x x from .inl rfl)
    have e := Nat.le_antisymm (rightRank g b) (rightRank g a)
    exact ⟨e,rightLocal g u e a,rightLocal g u e.symm b⟩
  · rintro ⟨_,⟨a,_,ha⟩,⟨b,_,hb⟩⟩
    funext z
    exact propext ⟨rightTrans g (.inr ⟨b,hb⟩),rightTrans g (.inr ⟨a,ha⟩)⟩

theorem lIff (g : Graded op rank) (u : LocalUnits op rank) (x y : S) :
    L op x y ↔ rank x = rank y ∧
      (∃ a, rank a = rank x ∧ op a x = y) ∧ (∃ a, rank a = rank y ∧ op a y = x) := by
  constructor
  · intro h
    unfold L at h
    have a : leftIdeal op x y := h.symm ▸ (show leftIdeal op y y from .inl rfl)
    have b : leftIdeal op y x := h ▸ (show leftIdeal op x x from .inl rfl)
    have e := Nat.le_antisymm (leftRank g b) (leftRank g a)
    exact ⟨e,leftLocal g u e a,leftLocal g u e.symm b⟩
  · rintro ⟨_,⟨a,_,ha⟩,⟨b,_,hb⟩⟩
    funext z
    exact propext ⟨leftTrans g (.inr ⟨b,hb⟩),leftTrans g (.inr ⟨a,ha⟩)⟩

theorem rTransfer (g : Graded op rank) (k : Graded alt rank)
    (u : LocalUnits op rank) (v : LocalUnits alt rank)
    (h : SameCells op alt rank) {x y : S} (a : R op x y) : R alt x y := by
  obtain ⟨e,⟨b,hb,eb⟩,⟨c,hc,ec⟩⟩ := (rIff g u x y).mp a
  refine (rIff k v x y).mpr ⟨e,⟨b,hb,?_⟩,⟨c,hc,?_⟩⟩
  · exact (h x b hb.symm (.inl ((congrArg rank eb).trans e.symm))).symm.trans eb
  · exact (h y c hc.symm (.inl ((congrArg rank ec).trans e))).symm.trans ec

theorem lTransfer (g : Graded op rank) (k : Graded alt rank)
    (u : LocalUnits op rank) (v : LocalUnits alt rank)
    (h : SameCells op alt rank) {x y : S} (a : L op x y) : L alt x y := by
  obtain ⟨e,⟨b,hb,eb⟩,⟨c,hc,ec⟩⟩ := (lIff g u x y).mp a
  refine (lIff k v x y).mpr ⟨e,⟨b,hb,?_⟩,⟨c,hc,?_⟩⟩
  · exact (h b x hb (.inl (by rw [eb,hb,e]))).symm.trans eb
  · exact (h c y hc (.inl (by rw [ec,hc,e]))).symm.trans ec

theorem greenAgree (g : Graded op rank) (k : Graded alt rank)
    (u : LocalUnits op rank) (v : LocalUnits alt rank) (h : SameCells op alt rank) :
    R op = R alt ∧ L op = L alt ∧ H op = H alt ∧ D op = D alt := by
  have r : R op = R alt := by
    funext x y
    exact propext ⟨rTransfer g k u v h,rTransfer k g v u (cellsSymm h)⟩
  have l : L op = L alt := by
    funext x y
    exact propext ⟨lTransfer g k u v h,lTransfer k g v u (cellsSymm h)⟩
  refine ⟨r,l,?_,?_⟩
  · funext x y
    unfold H
    rw [r,l]
  · funext x y
    unfold D
    rw [r,l]

end Layers
