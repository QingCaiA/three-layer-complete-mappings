import Model

namespace Lift
open Layers S
open scoped Classical
noncomputable section

variable {G : Type}

abbrev Requests (G : Type) := Nat → G → Nat → S G

def Taken (r : Requests G) (x : S G) : Prop := ∃ i g m, r i g m = x

def Unique (r : Requests G) : Prop :=
  ∀ ⦃i g m j h n⦄, r i g m = r j h n → i = j ∧ g = h ∧ m = n

def LeftShape (r : Requests G) : Prop :=
  ∀ i g m, (∃ t k, r i g m = top t k 0) ∨ ∃ x l, r i g m = mid i x l

def RightShape (r : Requests G) : Prop :=
  ∀ i g m, (∃ t u v, r i g m = top (2*t) u v) ∨ ∃ j y, r i g m = mid j y m

def encode (num : G → Nat) : S G → Nat
  | top i m n => code (2, code (i, code (m,n)))
  | mid i g l => code (1, code (i, code (num g,l)))
  | bot i m n => code (0, code (i, code (m,n)))

theorem encInj {num : G → Nat} (hn : Function.Injective num) :
    Function.Injective (encode num) := by
  intro x y e
  cases x <;> cases y <;>
    simp only [encode,codeInjective.eq_iff,Prod.mk.injEq,hn.eq_iff] at e <;> grind

theorem denumerable (cnt : ∃ num : G → Nat, Function.Injective num) : Denumerable (S G) :=
  ⟨⟨encode cnt.choose,encInj cnt.choose_spec⟩,⟨fun n => top n 0 0,fun {_ _} e => (top.inj e).1⟩⟩

theorem backfill {X Y : Type} (f : X → Y) (g : Y → X)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ k : X → Y, Function.Bijective k := by
  let M := fun x => ∀ A : X → Prop, (∀ i, (∀ y, g y ≠ i) → A i) →
    (∀ i, A i → A (g (f i))) → A x
  have start (x) (u : ∀ y, g y ≠ x) : M x := fun _ z _ => z x u
  have step (x) (h : M x) : M (g (f x)) := fun A z s => s x (h A z s)
  have prev (x) (h : M x) : (∀ y, g y ≠ x) ∨ ∃ i, M i ∧ g (f i) = x := by
    refine h (fun t => (∀ y, g y ≠ t) ∨ ∃ i, M i ∧ g (f i) = t)
      (fun _ u => .inl u) ?_
    intro i u
    refine .inr ⟨i,?_,rfl⟩
    rcases u with v | ⟨j,v,rfl⟩
    · exact start _ v
    · exact step _ v
  have inv (x) (h : ¬ M x) : ∃ y, g y = x := by
    apply Classical.byContradiction
    exact fun z => h (start x (fun y e => z ⟨y,e⟩))
  let k := fun x => if h : M x then f x else (inv x h).choose
  have move (x) (h : M x) : k x = f x := dite_eq_left h
  have stay (x) (h : ¬ M x) : g (k x) = x := by
    unfold k
    rw [dite_eq_right h]
    exact (inv x h).choose_spec
  refine ⟨k,?_,?_⟩
  · intro i j u
    by_cases a : M i <;> by_cases b : M j
    · exact hf ((move i a).symm.trans (u.trans (move j b)))
    · have e := (congrArg g ((move i a).symm.trans u)).trans (stay j b)
      exact (b (e ▸ step i a)).elim
    · have e := (congrArg g ((move j b).symm.trans u.symm)).trans (stay i a)
      exact (a (e ▸ step j b)).elim
    · exact (stay i a).symm.trans ((congrArg g u).trans (stay j b))
  · intro y
    by_cases a : M (g y)
    · obtain ⟨i,t,e⟩ := (prev _ a).resolve_left (fun z => z y rfl)
      exact ⟨i,(move i t).trans (hg e)⟩
    · exact ⟨g y,hg (stay _ a)⟩

def IsTop : S G → Prop
  | top .. => True
  | _ => False

abbrev Rest (r : Requests G) := {z : S G // ¬ IsTop z ∧ ¬ Taken r z}

theorem fillLeft (cnt : ∃ num : G → Nat, Function.Injective num)
    {r : Requests G} (hr : Unique r) (s : LeftShape r) :
    ∃ L : S G → S G, Function.Bijective L ∧
      (∀ i g m, L (mid i g m) = r i g m) ∧
      ∀ i m n, ∃ u v, L (top i m n) = top i u v := by
  have botFree (i m n) : ¬ Taken r (bot i m n) := by
    rintro ⟨j,g,k,e⟩
    rcases s j g k with ⟨_,_,u⟩|⟨_,_,u⟩ <;> cases u.symm.trans e
  let f : Nat × Nat × Nat → Rest r :=
    fun z => ⟨bot z.1 z.2.1 z.2.2,fun h => h,botFree _ _ _⟩
  let g : Rest r → Nat × Nat × Nat := fun z => (encode cnt.choose z.val,0,0)
  have hf : Function.Injective f := by
    rintro ⟨i,m,n⟩ ⟨j,k,l⟩ e
    have h : (bot i m n : S G) = bot j k l := congrArg Subtype.val e
    obtain ⟨rfl,rfl,rfl⟩ := bot.inj h
    rfl
  have hg : Function.Injective g := by
    intro i j e
    exact Subtype.ext (encInj cnt.choose_spec (congrArg Prod.fst e))
  obtain ⟨B,bi,bs⟩ := backfill f g hf hg
  let free := fun t k n => ¬ Taken r (top t k n)
  have odds (t k n) : free t k (2*n+1) := by
    rintro ⟨i,y,m,e⟩
    rcases s i y m with ⟨u,v,h⟩|⟨_,_,h⟩
    · have := (top.inj (h.symm.trans e)).2.2
      omega
    · cases h.symm.trans e
  let a := fun t k => (Grid.fillOdds _ (odds t k)).choose
  have ha (t k) : Function.Injective (a t k) ∧ (∀ n, free t k (a t k n)) ∧
      ∀ l, free t k l → ∃ n, a t k n = l := (Grid.fillOdds _ (odds t k)).choose_spec
  let L : S G → S G
    | top i m n => top i m (a i m n)
    | mid i y m => r i y m
    | bot i m n => (B (i,m,n)).val
  have bm (i m n j y l) (e : (B (i,m,n)).val = r j y l) : False :=
    (B (i,m,n)).property.2 ⟨j,y,l,e.symm⟩
  have bt (i m n j k l) (e : (B (i,m,n)).val = top j k l) : False :=
    (B (i,m,n)).property.1 (by rw [e]; trivial)
  refine ⟨L,⟨?_,?_⟩,fun _ _ _ => rfl,fun i m n => ⟨m,_,rfl⟩⟩
  · intro x y e
    cases x with
    | top i m n =>
      cases y with
      | top j u v =>
        obtain ⟨rfl,rfl,h⟩ := top.inj e
        rw [(ha i m).1 h]
      | mid j h k => exact ((ha i m).2.1 n ⟨j,h,k,e.symm⟩).elim
      | bot j k l => exact (bt j k l _ _ _ e.symm).elim
    | mid i z m =>
      cases y with
      | top j u v => exact ((ha j u).2.1 v ⟨i,z,m,e⟩).elim
      | mid j h k =>
        obtain ⟨rfl,rfl,rfl⟩ := hr e
        rfl
      | bot j k l => exact (bm j k l i z m e.symm).elim
    | bot i m n =>
      cases y with
      | top j k l => exact (bt i m n _ _ _ e).elim
      | mid j h k => exact (bm i m n j h k e).elim
      | bot j k l =>
        have u : (i,m,n) = (j,k,l) := bi (Subtype.ext e)
        cases u
        rfl
  · intro y
    by_cases h : Taken r y
    · obtain ⟨i,z,m,e⟩ := h
      exact ⟨mid i z m,e⟩
    by_cases u : IsTop y
    · cases y with
      | top i m n =>
        obtain ⟨k,e⟩ := (ha i m).2.2 n h
        exact ⟨top i m k,congrArg (top i m) e⟩
      | mid _ _ _ => cases u
      | bot _ _ _ => cases u
    obtain ⟨⟨i,m,n⟩,e⟩ := bs ⟨y,u,h⟩
    exact ⟨bot i m n,congrArg Subtype.val e⟩

theorem fillRight {r : Requests G} (hr : Unique r) (s : RightShape r)
    (sur : ∀ j y m, Taken r (mid j y m)) :
    ∃ R : S G → S G, Function.Bijective R ∧ (∀ i g m, R (mid i g m) = r i g m) ∧
      (∀ i m n, ∃ t, R (top i m n) = top t m n) ∧
      ∀ i l n, R (bot i l n) = bot i l n := by
  let free := fun m n t => ¬ Taken r (top t m n)
  have odds (m n k : Nat) : free m n (2*k+1) := by
    rintro ⟨i,y,u,e⟩
    rcases s i y u with ⟨t,v,w,h⟩ | ⟨_,_,h⟩
    · have := (top.inj (h.symm.trans e)).1
      omega
    · cases h.symm.trans e
  have noBot (i y u k m n) : r i y u ≠ bot k m n := by
    intro e
    rcases s i y u with ⟨_,_,_,h⟩ | ⟨_,_,h⟩ <;> cases h.symm.trans e
  let a := fun m n => (Grid.fillOdds _ (odds m n)).choose
  have spec (m n) : Function.Injective (a m n) ∧ (∀ i, free m n (a m n i)) ∧
      ∀ j, free m n j → ∃ i, a m n i = j := (Grid.fillOdds _ (odds m n)).choose_spec
  let R : S G → S G
    | top i m n => top (a m n i) m n
    | mid i g m => r i g m
    | bot i m n => bot i m n
  refine ⟨R,⟨?_,?_⟩,fun _ _ _ => rfl,fun i m n => ⟨_,rfl⟩,fun _ _ _ => rfl⟩
  · intro x y e
    cases x with
    | top i m n =>
      cases y with
      | top j u v =>
        obtain ⟨eq,rfl,rfl⟩ := top.inj e
        rw [(spec m n).1 eq]
      | mid j g u => exact ((spec m n).2.1 i ⟨j,g,u,e.symm⟩).elim
      | bot j u v => cases e
    | mid i g m =>
      cases y with
      | top j u v => exact ((spec u v).2.1 j ⟨i,g,m,e⟩).elim
      | mid j h u =>
        obtain ⟨rfl,rfl,rfl⟩ := hr e
        rfl
      | bot j u v => exact (noBot i g m j u v e).elim
    | bot i m n =>
      cases y with
      | top j u v => cases e
      | mid j g u => exact (noBot j g u i m n e.symm).elim
      | bot j u v => exact e
  · intro y
    cases y with
    | top t m n =>
      by_cases used : Taken r (top t m n)
      · obtain ⟨i,g,u,h⟩ := used
        exact ⟨mid i g u,h⟩
      · obtain ⟨i,hi⟩ := (spec m n).2.2 t used
        exact ⟨top i m n,congrArg (fun j => top j m n) hi⟩
    | mid j y m =>
      obtain ⟨i,g,u,h⟩ := sur j y m
      exact ⟨mid i g u,h⟩
    | bot i l n => exact ⟨bot i l n,rfl⟩

theorem complete [Grp G] {P a b} {q : Nat → Nat → G} {d : Nat → Nat → Nat → G}
    (cnt : ∃ num : G → Nat, Function.Injective num)
    {l r : Requests G} (li : Unique l) (ls : LeftShape l) (ri : Unique r) (rs : RightShape r)
    (sur : ∀ j y m, Taken r (mid j y m))
    (eq : ∀ i g m, op P a b q d (l i g m) (r i g m) = mid i g m) :
    HasCM (op P a b q d) := by
  obtain ⟨L,hl,ml,tl⟩ := fillLeft cnt li ls
  obtain ⟨R,hr,mr,tr,br⟩ := fillRight ri rs sur
  apply Grid.assemble hl hr
  intro z
  cases z with
  | top i m n =>
    obtain ⟨u,v,e⟩ := tl i m n
    obtain ⟨t,w⟩ := tr i m n
    rw [e,w]
    rfl
  | mid i g m => rw [ml,mr,eq]
  | bot i m n =>
    rw [br]
    cases L (bot i m n) <;> rfl

end
end Lift
