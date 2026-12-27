import FiniteBase
import Cut

/- Only the two upper levels are transported. The original infinite
bottom must be fixed when a finite base is simulated on Lift.S. -/
namespace Compact
open Layers F
open Lift (S Grp Numbered)
open scoped Classical
noncomputable section

variable {G B : Type}

def low (x : F G B) : Prop := rank x = 0

def oldLow (x : S G) : Prop := Lift.rank x = 0

def up : F G B → S G
  | top t m n => .top t m n
  | mid i x l => .mid i x l
  | bot _ => Lift.base

def down (o : B) : S G → F G B
  | .top t m n => top t m n
  | .mid i x l => mid i x l
  | .bot .. => bot o

private theorem isLowUp (x : F G B) : oldLow (up x) ↔ low x := by
  cases x <;> exact Iff.rfl

private theorem isLowDown (o : B) (y : S G) : low (down o y) ↔ oldLow y := by
  cases y <;> exact Iff.rfl

private theorem upDown (o : B) (y : S G) (h : ¬ oldLow y) : up (down o y) = y := by
  cases y <;> first | rfl | exact (h rfl).elim

private theorem downUp (o : B) (x : F G B) (h : ¬ low x) : down o (up x) = x := by
  cases x <;> first | rfl | exact (h rfl).elim

private theorem splice {X Y : Type} {A : X → Prop} {C : Y → Prop}
    (u : X → Y) (v : Y → X)
    (hu : ∀ x, C (u x) ↔ A x) (hv : ∀ y, A (v y) ↔ C y)
    (uv : ∀ y, ¬ C y → u (v y) = y) (vu : ∀ x, ¬ A x → v (u x) = x)
    {f : X → X} (hf : Function.Bijective f) (ht : ∀ x, A (f x) ↔ A x) :
    Function.Bijective (fun y => if C y then y else u (f (v y))) := by
  have eq (y) : C (u (f (v y))) ↔ C y := (hu _).trans ((ht _).trans (hv _))
  constructor
  · intro y z e
    simp only at e
    by_cases p : C y <;> by_cases q : C z
    · simpa only [p,q,ite_true] using e
    · rw [ite_eq_left p,ite_eq_right q] at e
      exact (q ((eq _).mp (e ▸ p))).elim
    · rw [ite_eq_right p,ite_eq_left q] at e
      exact (p ((eq _).mp (e.symm ▸ q))).elim
    · rw [ite_eq_right p,ite_eq_right q] at e
      have t := congrArg v e
      rw [vu _ (fun s => p ((hv _).mp ((ht _).mp s))),
        vu _ (fun s => q ((hv _).mp ((ht _).mp s)))] at t
      exact (uv y p).symm.trans ((congrArg u (hf.1 t)).trans (uv z q))
  · intro y
    by_cases p : C y
    · exact ⟨y,ite_eq_left p⟩
    obtain ⟨x,e⟩ := hf.2 (v y)
    have nx : ¬ A x := by
      intro h
      have k := (ht x).mpr h
      rw [e] at k
      exact p ((hv y).mp k)
    exact ⟨u x,by simp only [ite_eq_right (fun s => nx ((hu x).mp s)),vu _ nx,e,uv y p]⟩

theorem bottomSmall [Numbered B] : Cut.Small (low (G := G) (B := B)) := by
  let I := low (G := G) (B := B)
  let f : B → Subtype I := fun x => ⟨bot x,rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y e
      exact bot.inj (congrArg Subtype.val e)
    · rintro ⟨x,h⟩
      cases x with
      | bot r => exact ⟨r,rfl⟩
      | top _ _ _ => cases h
      | mid _ _ _ => cases h
  let g := fun x => (hf.2 x).choose
  have h (x) : f (g x) = x := (hf.2 x).choose_spec
  letI : Numbered (Subtype I) := ⟨Numbered.size B,fun x => Numbered.index (g x),
    fun {x y} e => (h x).symm.trans ((congrArg f (Numbered.bij.1 e)).trans (h y)),
    fun i => by
      obtain ⟨r,e⟩ := Numbered.bij (G := B) |>.2 i
      exact ⟨f r,(congrArg Numbered.index (hf.1 (h (f r)))).trans e⟩⟩
  exact Cut.smallOfNumbered I

variable [Grp G] {P : Nat → Nat → Prop} {a : Nat → Nat}
  {b : Nat → Nat → Nat} {q : Nat → Nat → G} {d : Nat → Nat → Nat → G}
  (o : B)

theorem bottomIdeal : Cut.Ideal (mul o P a b q d) low := by
  constructor
  · intro x y h
    cases x <;> first | cases h; done | cases y <;> rfl
  · intro x y h
    cases y <;> first | cases h; done | cases x <;> rfl

theorem upMul (x y : F G B) :
    up (mul o P a b q d x y) = Lift.op P a b q d (up x) (up y) := by
  cases x <;> cases y <;> simp [mul,up,Lift.op,Lift.base] <;> grind

theorem downMul (x y : S G) :
    down o (Lift.op P a b q d x y) = mul o P a b q d (down o x) (down o y) := by
  cases x <;> cases y <;> simp [mul,down,Lift.op,Lift.base] <;> grind

theorem conserve [Numbered B] {f : F G B → F G B}
    (hf : Function.Bijective f) (hg : Function.Injective (fun x => mul o P a b q d x (f x))) :
    (∀ x, low (f x) ↔ low x) ∧ (∀ x, low (mul o P a b q d x (f x)) ↔ low x) :=
  Cut.conserve (bottomIdeal o) bottomSmall hf hg

theorem toTight [Numbered B] (cm : HasCM (mul o P a b q d)) :
    Tight (Lift.op P a b q d) := by
  obtain ⟨f,hf,hg⟩ := cm
  obtain ⟨p,t⟩ := conserve o hf hg.1
  let k := fun y => if oldLow y then y else up (f (down o y))
  have u := splice up (down o) isLowUp (isLowDown o) (upDown o) (downUp o) hf p
  have v := splice up (down o) isLowUp (isLowDown o) (upDown o) (downUp o) hg t
  refine ⟨k,u,?_,fun i m n => ite_eq_left (show oldLow (.bot i m n) from rfl)⟩
  have eq : (fun y => Lift.op P a b q d y (k y)) =
      (fun y => if oldLow y then y else up (mul o P a b q d (down o y) (f (down o y)))) := by
    funext y
    unfold k
    by_cases h : oldLow y
    · rw [ite_eq_left h,ite_eq_left h]
      cases y <;> first | rfl | cases h
    · rw [ite_eq_right h,ite_eq_right h,upMul,upDown o y h]
  rw [eq]
  exact v

omit [Grp G] in
private theorem fixedLow {f : S G → S G} (hf : Function.Injective f)
    (fix : ∀ i m n, f (.bot i m n) = .bot i m n) :
    ∀ x, oldLow (f x) ↔ oldLow x := by
  have eq (x) (h : oldLow x) : f x = x := by
    cases x <;> first | exact fix _ _ _ | cases h
  intro x
  constructor
  · intro h
    exact (hf (eq _ h)) ▸ h
  · intro h
    rwa [eq x h]

theorem transfer {f : S G → S G}
    (hf : Function.Bijective f) (hg : Function.Bijective (fun x => Lift.op P a b q d x (f x)))
    (fix : ∀ i m n, f (.bot i m n) = .bot i m n) :
    ∃ k : F G B → F G B, Function.Bijective k ∧
      Function.Bijective (fun x => mul o P a b q d x (k x)) ∧
      (∀ i m n, f (.top i m n) = .top i m n → k (.top i m n) = .top i m n) ∧
      ∀ r, k (.bot r) = .bot r := by
  have p := fixedLow hf.1 fix
  have t := fixedLow hg.1 (fun i m n => by rw [fix]; rfl)
  let k := fun x => if low x then x else down o (f (up x))
  have u := splice (down o) up (isLowDown o) isLowUp (downUp o) (upDown o) hf p
  have v := splice (down o) up (isLowDown o) isLowUp (downUp o) (upDown o) hg t
  refine ⟨k,u,?_,?_,fun r => ite_eq_left (show low (.bot r : F G B) from rfl)⟩
  · have eq : (fun x => mul o P a b q d x (k x)) =
        (fun x => if low x then x else down o (Lift.op P a b q d (up x) (f (up x)))) := by
      funext x
      unfold k
      by_cases h : low x
      · rw [ite_eq_left h,ite_eq_left h]
        cases x <;> first | rfl | cases h
      · rw [ite_eq_right h,ite_eq_right h,downMul,downUp o x h]
    rw [eq]
    exact v
  · intro i m n e
    simp [k,low,rank,up,e,down]

theorem bridge [Numbered B] :
    HasCM (mul o P a b q d) ↔ Tight (Lift.op P a b q d) := by
  refine ⟨toTight o,?_⟩
  rintro ⟨f,hf,hg,fix⟩
  obtain ⟨k,u,v,_⟩ := transfer o hf hg fix
  exact ⟨k,u,v⟩

theorem unlimited (h : Grid.Support P) (cnt : Denumerable G) :
    ∃ k : F G B → F G B, Function.Bijective k ∧
      Function.Bijective (fun x => mul o P a b q d x (k x)) ∧
      (∀ i m n, k (.top i m n) = .top i m n) ∧ ∀ r, k (.bot r) = .bot r := by
  obtain ⟨f,hf,hg,u,v⟩ := Lift.unlimited (a := a) (b := b) (q := q) (d := d) h cnt
  obtain ⟨k,r,s,t,w⟩ := transfer o hf hg v
  exact ⟨k,r,s,fun i m n => t i m n (u i m n),w⟩

end
end Compact
