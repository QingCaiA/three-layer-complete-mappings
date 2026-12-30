import Cut

/- Exhaustion of the finite part of an arbitrary semigroup.  The quotient
   keeps a zero even when the collapsed ideal is empty. -/
namespace Cut
open Layers Lift
open scoped Classical
noncomputable section

variable {X : Type} {op : X → X → X} {I A : X → Prop}

def select (A : X → Prop) (x : X) : Option (Subtype A) :=
  if h : A x then some ⟨x,h⟩ else none

def part (op : X → X → X) (A : X → Prop) :
    Option (Subtype A) → Option (Subtype A) → Option (Subtype A)
  | some x, some y => select A (op x.val y.val)
  | _, _ => none

abbrev collapse (I : X → Prop) := select (fun x => ¬ I x)
abbrev quotient (op : X → X → X) (I : X → Prop) := part op (fun x => ¬ I x)

theorem selectSome (x : X) (y : Subtype A) : select A x = some y ↔ x = y.val := by
  constructor
  · unfold select
    split
    · exact fun e => congrArg Subtype.val (Option.some.inj e)
    · intro e
      cases e
  · rintro rfl
    exact dite_eq_left y.property

theorem collapseZero (x : X) : collapse I x = none ↔ I x := by
  by_cases h : I x
  · exact ⟨fun _ => h,fun _ => dite_eq_right (not_not_intro h)⟩
  · have e : collapse I x = some ⟨x,h⟩ := dite_eq_left h
    rw [e]
    exact ⟨fun t => (by cases t),fun t => (h t).elim⟩

theorem collapseOnto (u : ∃ x, I x) : Function.Surjective (collapse I) := by
  rintro (_|x)
  · obtain ⟨a,e⟩ := u
    exact ⟨a,(collapseZero a).mpr e⟩
  · exact ⟨x.val,dite_eq_left x.property⟩

theorem collapseMul (h : Ideal op I) (x y : X) :
    collapse I (op x y) = quotient op I (collapse I x) (collapse I y) := by
  by_cases a : I x
  · rw [(collapseZero _).mpr a,(collapseZero _).mpr (h.left x y a)]
    cases collapse I y <;> rfl
  by_cases b : I y
  · rw [(collapseZero _).mpr b,(collapseZero _).mpr (h.right x y b)]
    cases collapse I x <;> rfl
  have hx : collapse I x = some ⟨x,a⟩ := dite_eq_left a
  have hy : collapse I y = some ⟨y,b⟩ := dite_eq_left b
  rw [hx,hy]
  rfl

theorem quotientAssoc (h : Ideal op I)
    (assoc : ∀ x y z, op (op x y) z = op x (op y z)) :
    ∀ x y z, quotient op I (quotient op I x y) z = quotient op I x (quotient op I y z) := by
  rintro (_|x) (_|y) (_|z) <;> try rfl
  all_goals
    first
    | cases quotient op I (some x) (some y) <;> rfl
    | cases quotient op I (some y) (some z) <;> rfl
    | have hx : collapse I x.val = some x := dite_eq_left x.property
      have hy : collapse I y.val = some y := dite_eq_left y.property
      have hz : collapse I z.val = some z := dite_eq_left z.property
      rw [← hx,← hy,← hz,← collapseMul h,← collapseMul h,← collapseMul h,← collapseMul h,assoc]

theorem zeroFixed {z : X} (l : ∀ x, op z x = z) (r : ∀ x, op x z = z)
    {f : X → X} (hf : Function.Surjective f) (hg : Function.Injective (fun x => op x (f x))) :
    f z = z ∧ op z (f z) = z := by
  obtain ⟨x,hx⟩ := hf z
  have eq : op x (f x) = z := by rw [hx,r]
  have xz : x = z := hg (eq.trans (l _).symm)
  exact ⟨xz ▸ hx,l _⟩

theorem somePerm {f : Option X → Option X} (hf : Function.Bijective f) (e : f none = none) :
    ∃ u : X → X, Function.Bijective u ∧ ∀ x, f (some x) = some (u x) := by
  have ex (x) : ∃ y, f (some x) = some y := by
    cases h : f (some x) with
    | none => cases hf.1 (h.trans e.symm)
    | some y => exact ⟨y,rfl⟩
  let u := fun x => (ex x).choose
  have he (x) : f (some x) = some (u x) := (ex x).choose_spec
  refine ⟨u,⟨?_,?_⟩,he⟩
  · intro x y t
    exact Option.some.inj (hf.1 ((he x).trans ((congrArg some t).trans (he y).symm)))
  · intro y
    obtain ⟨x,hx⟩ := hf.2 (some y)
    cases x with
    | none => cases e.symm.trans hx
    | some x => exact ⟨x,Option.some.inj ((he x).symm.trans hx)⟩

theorem optionBij {u : X → X} (h : Function.Bijective u) :
    Function.Bijective (Option.map u) := by
  constructor
  · rintro (_|x) (_|y) e <;> try rfl
    · cases e
    · cases e
    · exact congrArg some (h.1 (Option.some.inj e))
  · rintro (_|y)
    · exact ⟨none,rfl⟩
    obtain ⟨x,rfl⟩ := h.2 y
    exact ⟨some x,rfl⟩

theorem partIff : HasCM (part op A) ↔ Piece op A := by
  constructor
  · rintro ⟨f,hf,hg⟩
    have z := zeroFixed (op := part op A) (z := none)
      (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl) hf.2 hg.1
    obtain ⟨u,hu,a⟩ := somePerm hf z.1
    obtain ⟨v,hv,b⟩ := somePerm hg z.2
    refine ⟨u,hu,v,hv,fun x => (selectSome _ _).mp ?_⟩
    have e := b x
    change part op A (some x) (f (some x)) = _ at e
    rw [a x] at e
    exact e
  · rintro ⟨u,hu,v,hv,p⟩
    refine ⟨Option.map u,optionBij hu,?_⟩
    have eq : (fun x => part op A x (Option.map u x)) = Option.map v := by
      funext x
      cases x with
      | none => rfl
      | some x => exact (selectSome _ (v x)).mpr (p x)
    rw [eq]
    exact optionBij hv

theorem quotientIff : HasCM (quotient op I) ↔ Outside op I := partIff

theorem glue (h : Ideal op I) (a : HasCM (inside h)) (b : HasCM (quotient op I)) : HasCM op := by
  obtain ⟨f,hf,hg⟩ := a
  obtain ⟨F,bi,bo,_⟩ := extend h hf hg (quotientIff.mp b)
  exact ⟨F,bi,bo⟩

theorem reesIff (h : Ideal op I) (s : Small I) :
    HasCM op ↔ HasCM (inside h) ∧ HasCM (quotient op I) :=
  (splitSmall h s).trans (and_congr_right fun _ => quotientIff.symm)

variable {Y : Type}

abbrev Cell (σ : X → Y) (i : Y) := {x // σ x = i}

def fuse (σ : X → Y) (u : ∀ i, Cell σ i → Cell σ i) (x : X) : X :=
  (u (σ x) ⟨x,rfl⟩).val

theorem fuseEq (σ : X → Y) (u : ∀ i, Cell σ i → Cell σ i)
    {x : X} {i : Y} (e : σ x = i) : fuse σ u x = (u i ⟨x,e⟩).val := by
  subst i
  rfl

theorem fuseBij (σ : X → Y) (u : ∀ i, Cell σ i → Cell σ i)
    (hu : ∀ i, Function.Bijective (u i)) : Function.Bijective (fuse σ u) := by
  have loc (x) : σ (fuse σ u x) = σ x := (u _ ⟨x,rfl⟩).property
  constructor
  · intro x y e
    have t := (loc x).symm.trans ((congrArg σ e).trans (loc y))
    rw [fuseEq σ u t] at e
    have vv : u (σ y) ⟨x,t⟩ = u (σ y) ⟨y,rfl⟩ := Subtype.ext e
    exact congrArg Subtype.val ((hu (σ y)).1 vv)
  · intro y
    obtain ⟨⟨x,h⟩,e⟩ := (hu (σ y)).2 ⟨y,rfl⟩
    exact ⟨x,(fuseEq σ u h).trans (congrArg Subtype.val e)⟩

theorem combine (σ : X → Y) (t : ∀ i, Piece op (fun x => σ x = i)) : HasCM op := by
  let u := fun i => (t i).choose
  let v := fun i => (t i).choose_spec.2.choose
  have hu (i) : Function.Bijective (u i) := (t i).choose_spec.1
  have hv (i) : Function.Bijective (v i) := (t i).choose_spec.2.choose_spec.1
  have e : (fun x => op x (fuse σ u x)) = fuse σ v :=
    funext fun x => (t (σ x)).choose_spec.2.choose_spec.2 ⟨x,rfl⟩
  exact ⟨fuse σ u,fuseBij σ u hu,e.symm ▸ fuseBij σ v hv⟩

theorem partitionIff (σ : X → Y)
    (rigid : ∀ f : X → X, Function.Bijective f → Function.Bijective (fun x => op x (f x)) →
      ∀ x, σ (f x) = σ x ∧ σ (op x (f x)) = σ x) :
    HasCM op ↔ ∀ i, Piece op (fun x => σ x = i) := by
  refine ⟨?_,combine σ⟩
  rintro ⟨f,hf,hg⟩ i
  have e := rigid f hf hg
  apply pieceOf hf hg
  · intro x
    simp only [(e x).1]
  · intro x
    simp only [(e x).2]

/-- Arbitrary, possibly overlapping finite ideals. Every membership pattern
    is independent, including the common exterior. -/
theorem familyIff (U : Y → X → Prop) (a : ∀ i, Ideal op (U i)) (b : ∀ i, Small (U i)) :
    HasCM op ↔ ∀ pattern : Y → Prop, Piece op (fun x => (fun i => U i x) = pattern) := by
  apply partitionIff (fun x i => U i x)
  intro f hf hg x
  have e (i) := conserve (a i) (b i) hf hg.1
  exact ⟨funext fun i => propext ((e i).1 x),funext fun i => propext ((e i).2 x)⟩

theorem principal (assoc : ∀ x y z, op (op x y) z = op x (op y z)) (x : X) :
    Ideal op (ideal op x) := by
  constructor
  · intro y z
    rintro (rfl|⟨a,rfl⟩|⟨b,rfl⟩|⟨a,b,rfl⟩)
    · exact .inr (.inr (.inl ⟨z,rfl⟩))
    · exact .inr (.inr (.inr ⟨a,z,rfl⟩))
    · exact .inr (.inr (.inl ⟨op b z,assoc _ _ _⟩))
    · exact .inr (.inr (.inr ⟨a,op b z,assoc _ _ _⟩))
  · intro y z
    rintro (rfl|⟨a,rfl⟩|⟨b,rfl⟩|⟨a,b,rfl⟩)
    · exact .inr (.inl ⟨y,rfl⟩)
    · exact .inr (.inl ⟨op y a,(assoc _ _ _).symm⟩)
    · exact .inr (.inr (.inr ⟨y,b,(assoc _ _ _).symm⟩))
    · exact .inr (.inr (.inr ⟨op y a,b,by rw [assoc y a x,assoc y (op a x) b]⟩))

theorem principalLeast (h : Ideal op I) {x : X} (hx : I x) :
    ∀ y, ideal op x y → I y := by
  rintro y (rfl|⟨a,rfl⟩|⟨b,rfl⟩|⟨a,b,rfl⟩)
  · exact hx
  · exact h.right _ _ hx
  · exact h.left _ _ hx
  · exact h.left _ _ (h.right _ _ hx)

def core (op : X → X → X) (x : X) := Small (ideal op x)

theorem coreUnion (assoc : ∀ x y z, op (op x y) z = op x (op y z)) (x : X) :
    core op x ↔ ∃ U, Ideal op U ∧ Small U ∧ U x :=
  ⟨fun hx => ⟨_,principal assoc x,hx,.inl rfl⟩,fun ⟨_,h,s,t⟩ =>
    smallSubset s (principalLeast h t)⟩

theorem coreIdeal (assoc : ∀ x y z, op (op x y) z = op x (op y z)) :
    Ideal op (core op) := by
  constructor
  · intro x y hx
    exact (coreUnion assoc _).mpr ⟨_,principal assoc x,hx,.inr (.inr (.inl ⟨y,rfl⟩))⟩
  · intro x y hy
    exact (coreUnion assoc _).mpr ⟨_,principal assoc y,hy,.inr (.inl ⟨x,rfl⟩)⟩

def symbol (op : X → X → X) (x : X) : Option (X → Prop) :=
  if core op x then some (ideal op x) else none

theorem localClass (assoc : ∀ x y z, op (op x y) z = op x (op y z))
    {x y : X} (hx : core op x) (same : ∀ U, Ideal op U → Small U → (U y ↔ U x)) :
    ideal op y = ideal op x := by
  have yx := (same _ (principal assoc x) hx).mpr (.inl rfl)
  have sub := principalLeast (principal assoc x) yx
  have xy := (same _ (principal assoc y) (smallSubset hx sub)).mp (.inl rfl)
  exact funext fun z => propext ⟨sub z,principalLeast (principal assoc y) xy z⟩

theorem symbolEq (assoc : ∀ x y z, op (op x y) z = op x (op y z))
    {x y : X} (same : ∀ U, Ideal op U → Small U → (U y ↔ U x)) :
    symbol op y = symbol op x := by
  by_cases h : core op x
  · have e := localClass assoc h same
    unfold symbol core
    rw [e]
  have k : ¬ core op y := by
    intro t
    have e := localClass assoc t (fun U a b => (same U a b).symm)
    exact h (show Small (ideal op x) from e.symm ▸ t)
  rw [symbol,symbol,ite_eq_right k,ite_eq_right h]

theorem coreRigid (assoc : ∀ x y z, op (op x y) z = op x (op y z))
    (f : X → X) (hf : Function.Bijective f) (hg : Function.Bijective (fun x => op x (f x)))
    (x : X) : symbol op (f x) = symbol op x ∧ symbol op (op x (f x)) = symbol op x :=
  ⟨symbolEq assoc fun _ a b => (conserve a b hf hg.1).1 x,
   symbolEq assoc fun _ a b => (conserve a b hf hg.1).2 x⟩

theorem symbolNone (op : X → X → X) :
    (fun x => symbol op x = none) = (fun x => ¬ core op x) := by
  funext x
  by_cases e : core op x <;> simp [symbol,e]

theorem symbolSome {x : X} (hx : core op x) :
    (fun y => symbol op y = some (ideal op x)) = (fun y => ideal op y = ideal op x) := by
  funext y
  apply propext
  constructor
  · unfold symbol
    split
    · exact Option.some.inj
    · intro e
      cases e
  · intro e
    unfold symbol core
    rw [e,ite_eq_left (show Small (ideal op x) from hx)]

theorem factorIff {x : X} :
    HasCM (factorOp (ideal op) op x) ↔ Piece op (fun y => ideal op y = ideal op x) := by
  have e : factorOp (ideal op) op x = part op (fun y => ideal op y = ideal op x) := by
    funext a b
    cases a <;> cases b <;> rfl
  rw [e,partIff]

theorem emptyPiece (e : ∀ x, ¬ A x) : Piece op A :=
  ⟨id,⟨fun {_ _} t => t,fun x => ⟨x,rfl⟩⟩,id,⟨fun {_ _} t => t,fun x => ⟨x,rfl⟩⟩,
    fun x => (e x.val x.property).elim⟩

/-- Peel off all finite principal ideals simultaneously.  The core and the
    number of its classes may both be infinite. The rest is a single Rees
    quotient with no imposed condition on the sizes of its classes. -/
theorem coreIff (assoc : ∀ x y z, op (op x y) z = op x (op y z)) :
    HasCM op ↔ HasCM (quotient op (core op)) ∧
      ∀ x, core op x → HasCM (factorOp (ideal op) op x) := by
  rw [partitionIff (symbol op) (coreRigid assoc),quotientIff]
  constructor
  · intro h
    refine ⟨?_,fun x hx => factorIff.mpr ?_⟩
    · unfold Outside
      rw [← symbolNone]
      exact h none
    · rw [← symbolSome hx]
      exact h _
  · rintro ⟨ext,u⟩ (_|U)
    · rw [symbolNone]
      exact ext
    by_cases h : ∃ x, symbol op x = some U
    · obtain ⟨x,hx⟩ := h
      unfold symbol at hx
      split at hx
      · rename_i t
        have e := Option.some.inj hx
        rw [← e,symbolSome t]
        exact factorIff.mp (u x t)
      · cases hx
    exact emptyPiece fun x e => h ⟨x,e⟩

theorem allFinitePrincipal (assoc : ∀ x y z, op (op x y) z = op x (op y z))
    (h : ∀ x, Small (ideal op x)) :
    HasCM op ↔ ∀ x, HasCM (factorOp (ideal op) op x) := by
  rw [coreIff assoc]
  exact ⟨fun t x => t.2 x (h x),fun u => ⟨quotientIff.mpr (emptyPiece fun x a => a (h x)),
    fun x _ => u x⟩⟩

end
end Cut
