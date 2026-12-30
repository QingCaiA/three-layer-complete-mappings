import Tight
import Supply
import Core

namespace Bi
open Layers Lift Lift.S
open scoped Classical
noncomputable section

def Spare (W : T → Prop) : Prop :=
  (∀ i, Unbd tn (fun t => t.1 = i ∧ ¬ W t)) ∧
  ∀ p : Nat × Nat, Unbd tn (fun t => t.2 = p ∧ ¬ W t)

variable {G : Type}

/-- First inject all top requests into unused positions, preserving
the required coordinate. Shift only along chains starting at a used
position, so that all unused positions are reached. -/
theorem topShift {I : Type} (k : T → I) (used : T → Prop)
    (sp : ∀ i, Unbd tn (fun t => k t = i ∧ ¬ used t)) :
    ∃ a : T → T, Function.Injective a ∧ (∀ t, k (a t) = k t ∧ ¬ used (a t)) ∧
      ∀ s, ¬ used s → ∃ t, a t = s := by
  obtain ⟨f,inj,h⟩ := allocate tn tnInj (fun x t => k t = k x ∧ ¬ used t) (fun x => sp (k x))
  let M := fun t => ∀ X : T → Prop, (∀ i, used i → X i) →
    (∀ i, X i → X (f i)) → X t
  have start (t) (u : used t) : M t := fun _ b _ => b t u
  have step (t) (u : M t) : M (f t) := fun X b c => c t (u X b c)
  have prev (t) (u : M t) : used t ∨ ∃ s, M s ∧ f s = t := by
    refine u (fun z => used z ∨ ∃ s, M s ∧ f s = z) (fun _ d => .inl d) ?_
    intro j e
    refine .inr ⟨j,?_,rfl⟩
    rcases e with w|⟨i,v,rfl⟩
    · exact start j w
    · exact step i v
  let a := fun t => if M t then f t else t
  have move (t) (u : M t) : a t = f t := ite_eq_left u
  have stay (t) (u : ¬ M t) : a t = t := ite_eq_right u
  refine ⟨a,?_,?_,?_⟩
  · intro s t e
    by_cases sm : M s <;> by_cases tm : M t
    · rw [move s sm,move t tm] at e
      exact inj e
    · rw [move s sm,stay t tm] at e
      exact (tm (e ▸ step s sm)).elim
    · rw [stay s sm,move t tm] at e
      exact (sm (e.symm ▸ step t tm)).elim
    · rwa [stay s sm,stay t tm] at e
  · intro t
    by_cases u : M t
    · rw [move t u]
      exact h t
    · rw [stay t u]
      exact ⟨rfl,fun d => u (start t d)⟩
  · intro s d
    by_cases u : M s
    · obtain ⟨t,v,e⟩ := (prev s u).resolve_left d
      exact ⟨t,(move t v).trans e⟩
    · exact ⟨s,stay s u⟩

private theorem fillSide {I : Type} (k : T → I) {r : Requests G} {W : T → Prop}
    (sp : ∀ i, Unbd tn (fun t => k t = i ∧ ¬ W t))
    (inj : Unique r) (sur : ∀ i x m, Taken r (mid i x m))
    (w : ∀ t, Taken r (useTop t) → W t) (nb : ∀ i m n, ¬ Taken r (bot i m n)) :
    ∃ L : S G → S G, Function.Bijective L ∧
      (∀ i g m, L (mid i g m) = r i g m) ∧
      (∀ i m n, L (bot i m n) = bot i m n) ∧
      ∀ t, ∃ s, L (useTop t) = useTop s ∧ k s = k t := by
  have free (i) : Unbd tn (fun t => k t = i ∧ ¬ Taken r (useTop t)) := by
    intro n
    obtain ⟨t,b,e,d⟩ := sp i n
    exact ⟨t,b,e,fun u => d (w t u)⟩
  obtain ⟨a,ai,ah,ao⟩ := topShift k (fun t => Taken r (useTop t)) free
  let L : S G → S G
    | top i m n => useTop (a (i,m,n))
    | mid i g m => r i g m
    | bot i m n => bot i m n
  refine ⟨L,⟨?_,?_⟩,fun _ _ _ => rfl,fun _ _ _ => rfl,fun t => ⟨a t,rfl,(ah t).1⟩⟩
  · intro x y e
    cases x with
    | top i m n =>
      cases y with
      | top j u v =>
        have z : (i,m,n) = (j,u,v) := ai (useTopInj e)
        exact congrArg useTop z
      | mid j g u => exact ((ah (i,m,n)).2 ⟨j,g,u,e.symm⟩).elim
      | bot _ _ _ => cases e
    | mid i x m =>
      cases y with
      | top j u v => exact ((ah (j,u,v)).2 ⟨i,x,m,e⟩).elim
      | mid j g u =>
        obtain ⟨rfl,rfl,rfl⟩ := inj e
        rfl
      | bot j u v => exact (nb j u v ⟨i,x,m,e⟩).elim
    | bot i m n =>
      cases y with
      | top _ _ _ => cases e
      | mid j g u => exact (nb i m n ⟨j,g,u,e.symm⟩).elim
      | bot _ _ _ => exact e
  · intro y
    by_cases h : Taken r y
    · obtain ⟨i,g,m,e⟩ := h
      exact ⟨mid i g m,e⟩
    cases y with
    | top i m n =>
      obtain ⟨t,e⟩ := ao (i,m,n) h
      exact ⟨useTop t,congrArg useTop e⟩
    | mid i x m => exact (h (sur i x m)).elim
    | bot i m n => exact ⟨bot i m n,rfl⟩

theorem tightFinish [Grp G] {P : Nat → Nat → Prop} {q : Nat → Nat → G} {A : Act G}
    {l r : Requests G} {W : T → Prop} (sp : Spare W) (li : Unique l) (ri : Unique r)
    (ls : ∀ i x m, Taken l (mid i x m)) (rs : ∀ i x m, Taken r (mid i x m))
    (wl : ∀ t, Taken l (useTop t) → W t) (wr : ∀ t, Taken r (useTop t) → W t)
    (eq : ∀ i g m, prod P q A (l i g m) (r i g m) = mid i g m) :
    Compact.Tight (prod P q A) := by
  have bl (t u v) : ¬ Taken l (bot t u v) := by
    rintro ⟨i,g,m,e⟩
    have h := eq i g m
    rw [e] at h
    cases d : r i g m <;> rw [d] at h <;> cases h
  have br (t u v) : ¬ Taken r (bot t u v) := by
    rintro ⟨i,g,m,e⟩
    have h := eq i g m
    rw [e] at h
    cases d : l i g m <;> rw [d] at h <;> cases h
  obtain ⟨L,hl,ml,fl,tl⟩ := fillSide Prod.fst sp.1 li ls wl bl
  obtain ⟨R,hr,mr,fr,tr⟩ := fillSide Prod.snd sp.2 ri rs wr br
  have e (z) : prod P q A (L z) (R z) = z := by
    cases z with
    | top i m n =>
      obtain ⟨⟨j,u,v⟩,d,a⟩ := tl (i,m,n)
      obtain ⟨⟨k,w,y⟩,f,b⟩ := tr (i,m,n)
      change j = i at a
      change (w,y) = (m,n) at b
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj b
      subst j
      simp only [useTop] at d f
      rw [d,f]
      rfl
    | mid _ _ _ => rw [ml,mr,eq]
    | bot _ _ _ => rw [fl,fr]; rfl
  let g := fun z => (hl.2 z).choose
  have lg (z) : L (g z) = z := (hl.2 z).choose_spec
  have gl (z) : g (L z) = z := hl.1 (lg _)
  have bij : Function.Bijective g :=
    ⟨fun {x y} u => (lg x).symm.trans ((congrArg L u).trans (lg y)), fun x => ⟨L x,gl x⟩⟩
  refine ⟨fun x => R (g x),⟨fun {_ _} u => bij.1 (hr.1 u),?_⟩,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := hr.2 x
    exact ⟨L y,congrArg R (gl _)⟩
  · have same : (fun x => prod P q A x (R (g x))) = g := by
      funext x
      exact (congrArg (fun t => prod P q A t (R (g x))) (lg x).symm).trans (e _)
    rw [same]
    exact bij
  · intro i m n
    exact (congrArg R (hl.1 ((lg _).trans (fl i m n).symm))).trans (fr _ _ _)

end
end Bi
