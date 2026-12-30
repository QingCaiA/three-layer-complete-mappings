import Action
import Completion

namespace Bi
open Layers Lift Lift.S
open scoped Classical
noncomputable section

def Unbd {X : Type} (num : X → Nat) (R : X → Prop) : Prop :=
  ∀ n, ∃ x, n < num x ∧ R x

theorem allocate {I X : Type} {num : X → Nat} (enc : I → Nat) (inj : Function.Injective enc)
    (R : I → X → Prop) (h : ∀ i, Unbd num (R i)) :
    ∃ f : I → X, Function.Injective f ∧ ∀ i, R i (f i) := by
  have bound (n b : Nat) : ∃ c, b ≤ c ∧ ∀ i, enc i = n → ∃ x, num x = c ∧ R i x := by
    by_cases z : ∃ i, enc i = n
    · obtain ⟨i,rfl⟩ := z
      obtain ⟨x,s,r⟩ := h i b
      refine ⟨num x,Nat.le_of_lt s,?_⟩
      intro j e
      rw [inj e]
      exact ⟨x,rfl,r⟩
    · exact ⟨b,Nat.le_refl _,fun i e => (z ⟨i,e⟩).elim⟩
  let B : Nat → Nat := Nat.rec 0 (fun n b => (bound n (b+1)).choose)
  have inc (n) : B n < B (n+1) := (bound n (B n+1)).choose_spec.1
  have mono {a b} (l : a ≤ b) : B a ≤ B b := by
    induction l with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (inc _))
  have see (i) : ∃ x, num x = B (enc i+1) ∧ R i x :=
    (bound (enc i) (B (enc i)+1)).choose_spec.2 i rfl
  refine ⟨fun i => (see i).choose,?_,fun i => (see i).choose_spec.2⟩
  intro i j e
  have k := (see i).choose_spec.1.symm.trans ((congrArg num e).trans (see j).choose_spec.1)
  apply inj
  rcases Nat.lt_trichotomy (enc i) (enc j) with lt|eq|gt
  · exact ((Nat.ne_of_lt (Nat.lt_of_le_of_lt (mono lt) (inc (enc j)))) k).elim
  · exact eq
  · exact ((Nat.ne_of_lt (Nat.lt_of_le_of_lt (mono gt) (inc (enc i)))) k.symm).elim

def tn (t : T) : Nat := code (t.1,code t.2)

theorem tnInj : Function.Injective tn := by
  rintro ⟨i,m,n⟩ ⟨j,s,u⟩ e
  simpa only [tn,codeInjective.eq_iff,Prod.mk.injEq] using e

def useTop {G : Type} (t : T) : S G := top t.1 t.2.1 t.2.2



variable {G : Type}

private theorem enumerateRows {r : Requests G}
    (spare : ∀ i, Unbd tn (fun t => t.1 = i ∧ ¬ Taken r (useTop t))) (i : Nat) :
    ∃ f : Nat × Nat → T, Function.Injective f ∧
      (∀ p, (f p).1 = i ∧ ¬ Taken r (useTop (f p))) ∧
      ∀ t, t.1 = i → ¬ Taken r (useTop t) → ∃ p, f p = t := by
  let Y := {t : T // t.1 = i ∧ ¬ Taken r (useTop t)}
  obtain ⟨u,inj,ok⟩ := allocate code codeInjective
    (fun _ t => t.1 = i ∧ ¬ Taken r (useTop t)) (fun _ => spare i)
  let g : Nat × Nat → Y := fun p => ⟨u p,ok p⟩
  let k : Y → Nat × Nat := fun t => t.val.2
  have gi : Function.Injective g := fun {_ _} e => inj (congrArg Subtype.val e)
  have ki : Function.Injective k := by
    intro s t e
    exact Subtype.ext (Prod.ext (s.property.1.trans t.property.1.symm) e)
  obtain ⟨a,bi,bs⟩ := backfill g k gi ki
  refine ⟨fun p => (a p).val,fun {_ _} e => bi (Subtype.ext e),fun p => (a p).property,?_⟩
  intro t s d
  obtain ⟨p,e⟩ := bs ⟨t,s,d⟩
  exact ⟨p,congrArg Subtype.val e⟩

theorem useTopInj : Function.Injective (useTop (G := G)) := by
  rintro ⟨i,m,n⟩ ⟨j,s,t⟩ e
  simpa only [useTop,S.top.injEq,Prod.mk.injEq] using e



private theorem completeLeft (cnt : ∃ num : G → Nat, Function.Injective num)
    {r : Requests G} (hr : Unique r)
    (s : ∀ i g m, (∃ t, r i g m = useTop t) ∨ ∃ x k, r i g m = mid i x k)
    (spare : ∀ i, Unbd tn (fun t => t.1 = i ∧ ¬ Taken r (useTop t))) :
    ∃ L : S G → S G, Function.Bijective L ∧
      (∀ i g m, L (mid i g m) = r i g m) ∧
      ∀ i m n, ∃ u v, L (top i m n) = top i u v := by
  have botFree (i m n) : ¬ Taken r (bot i m n) := by
    rintro ⟨j,g,k,e⟩
    rcases s j g k with ⟨_,u⟩|⟨_,_,u⟩ <;> cases u.symm.trans e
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
  let a := fun i => (enumerateRows spare i).choose
  have ha (i) : Function.Injective (a i) ∧
      (∀ p, (a i p).1 = i ∧ ¬ Taken r (useTop (a i p))) ∧
      ∀ t, t.1 = i → ¬ Taken r (useTop t) → ∃ p, a i p = t :=
    (enumerateRows spare i).choose_spec
  let L : S G → S G
    | top i m n => useTop (a i (m,n))
    | mid i y m => r i y m
    | bot i m n => (B (i,m,n)).val
  have bm (i m n j y l) (e : (B (i,m,n)).val = r j y l) : False :=
    (B (i,m,n)).property.2 ⟨j,y,l,e.symm⟩
  have bt (i m n j k l) (e : (B (i,m,n)).val = top j k l) : False :=
    (B (i,m,n)).property.1 (by rw [e]; trivial)
  refine ⟨L,⟨?_,?_⟩,fun _ _ _ => rfl,?_⟩
  · intro x y e
    cases x with
    | top i m n =>
      cases y with
      | top j u v =>
        have k : a i (m,n) = a j (u,v) := useTopInj e
        have s := ((ha i).2.1 (m,n)).1.symm.trans
          ((congrArg Prod.fst k).trans ((ha j).2.1 (u,v)).1)
        subst j
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((ha i).1 k)
        rfl
      | mid j h k => exact (((ha i).2.1 (m,n)).2 ⟨j,h,k,e.symm⟩).elim
      | bot j k l => exact (bt j k l _ _ _ e.symm).elim
    | mid i z m =>
      cases y with
      | top j u v => exact (((ha j).2.1 (u,v)).2 ⟨i,z,m,e⟩).elim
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
        obtain ⟨⟨k,l⟩,e⟩ := (ha i).2.2 (i,m,n) rfl h
        exact ⟨top i k l,congrArg useTop e⟩
      | mid _ _ _ => cases u
      | bot _ _ _ => cases u
    obtain ⟨⟨i,m,n⟩,e⟩ := bs ⟨y,u,h⟩
    exact ⟨bot i m n,congrArg Subtype.val e⟩
  · intro i m n
    refine ⟨(a i (m,n)).2.1,(a i (m,n)).2.2,?_⟩
    exact congrArg (fun t => top t (a i (m,n)).2.1 (a i (m,n)).2.2) ((ha i).2.1 (m,n)).1

theorem finish [Grp G] {P : Nat → Nat → Prop} {q : Nat → Nat → G} {A : Act G}
    (cnt : ∃ num : G → Nat, Function.Injective num) {l r : Requests G} (li : Unique l)
    (ls : ∀ i g m, (∃ t, l i g m = useTop t) ∨ ∃ x k, l i g m = mid i x k)
    (spare : ∀ i, Unbd tn (fun t => t.1 = i ∧ ¬ Taken l (useTop t)))
    (ri : Unique r) (rs : RightShape r) (sur : ∀ j y m, Taken r (mid j y m))
    (eq : ∀ i g m, prod P q A (l i g m) (r i g m) = mid i g m) : HasCM (prod P q A) := by
  obtain ⟨L,hl,ml,tl⟩ := completeLeft cnt li ls spare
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
end Bi
