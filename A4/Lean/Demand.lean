import Bounds
import Supply

namespace Bi
open Layers Lift Lift.S Lift.Count
open scoped Classical

variable {G : Type}

namespace Demand

def source [Grp G] : S G → Nat × G
  | mid j y _ => (j,y)
  | _ => (0,Grp.one)

def suffix : S G → Nat
  | mid _ _ m => m
  | _ => 0

theorem shortTop (out : S G → S G) (B : Nat) :
    ∃ D, ∀ t, tn t ≤ B → suffix (out (useTop t)) ≤ D := by
  let d := fun n => if h : ∃ t, tn t = n then h.choose else (0,0,0)
  have e (t) : d (tn t) = t := by
    have w : ∃ s, tn s = tn t := ⟨t,rfl⟩
    unfold d
    rw [dite_eq_left w]
    exact tnInj w.choose_spec
  obtain ⟨D,b⟩ := Grid.finiteBound (fun n => suffix (out (useTop (d n)))) B
  refine ⟨D,fun t h => ?_⟩
  have w := b (tn t) h
  rw [e] at w
  exact w

/- A finite rectangle bounds the codes of all edges which occur only
   finitely often within it. No restriction on the other edges. -/
theorem finiteRare (A : Act G) (n k : Nat) :
    ∃ B, ∀ i j, i ≤ n → j ≤ k → ∀ t, B < tn t → A.dom t j → A.a t j = i → Reach A i j := by
  have cell (i j) : ∃ d, ∀ t, d < tn t → A.dom t j → A.a t j = i → Reach A i j := by
    by_cases h : Reach A i j
    · exact ⟨0,fun _ _ _ _ => h⟩
    apply Classical.byContradiction
    intro no
    apply h
    intro d
    apply Classical.byContradiction
    intro absent
    exact no ⟨d,fun t gt dom e => (absent ⟨t,gt,dom,e⟩).elim⟩
  let row := fun i => Grid.finiteBound (fun j => (cell i j).choose) k
  obtain ⟨B,b⟩ := Grid.finiteBound (fun i => (row i).choose) n
  refine ⟨B,?_⟩
  intro i j u v t gt
  exact (cell i j).choose_spec t
    (Nat.lt_of_le_of_lt (Nat.le_trans ((row i).choose_spec j v) (b i u)) gt)

end Demand

open Demand

variable [Grp G] [Numbered G] {P : Nat → Nat → Prop} {q : Nat → Nat → G} {A : Act G}

/-- For a finite target set X, retain every deep column and all sources
    of sufficiently late top actions into X. A missing suffix beyond the
    finite exceptions forces simultaneous injections for all group tags. -/
theorem demand (nw : ¬ Grid.Wide P) (om : Gaps A) (cm : HasCM (prod P q A))
    {X Y : Nat → Prop} (fin : ∃ n, ∀ i, X i → i ≤ n)
    (includeDeep : ∀ j, Grid.Deep P j → Y j)
    {B : Nat} (late : ∀ t j, B < tn t → A.dom t j → X (A.a t j) → Y j) :
    FitsIn X Y := by
  obtain ⟨L,_,deep,_⟩ := Grid.narrow nw
  obtain ⟨n,bd⟩ := fin
  obtain ⟨f,hf,hp⟩ := cm
  let out := fun x => prod P q A x (f x)
  obtain ⟨D,smallMid⟩ := boundBox (fun i l v => suffix (out (mid i v l))) n L
  obtain ⟨K,smallTop⟩ := shortTop out B
  obtain ⟨m,gt,gap⟩ := om (max D K)
  let x := fun z : Nat × G => (hp.2 (mid z.1 z.2 m)).choose
  have ex (z) : out (x z) = mid z.1 z.2 m := (hp.2 _).choose_spec
  let p := fun z => source (f (x z))
  have step (u : S G) (i : Nat) (g : G) (ok : X i)
      (e : prod P q A u (f u) = mid i g m) : ∃ j w, f u = mid j w m ∧ Y j := by
    have suffixEq : suffix (out u) = m := by unfold out; rw [e]; rfl
    generalize f u = y at e
    cases u <;> cases y <;> simp [prod,base] at e
    · rename_i a b c j w r
      split at e
      case isFalse => cases e
      rename_i dom
      obtain ⟨hi,_,hr⟩ := mid.inj e
      have large : B < tn (a,b,c) := by
        apply Nat.lt_of_not_ge
        intro le
        have h := smallTop (a,b,c) le
        change suffix (out (top a b c)) ≤ K at h
        rw [suffixEq] at h
        exact Nat.not_lt_of_ge (Nat.le_trans h (Nat.le_max_right _ _)) gt
      exact ⟨j,w,congrArg (mid j w) hr,late _ j large dom (hi.symm ▸ ok)⟩
    · rename_i a v l t b c
      split at e
      case isFalse => cases e
      rename_i dom
      exact (gap (t,b,c) l dom (mid.inj e).2.2).elim
    · rename_i a v l j w r
      split at e
      case isFalse => cases e
      rename_i h
      obtain ⟨hi,_,hr⟩ := mid.inj e
      have large : L < l := by
        apply Nat.lt_of_not_ge
        intro le
        have z := smallMid a l v (bd a (hi.symm ▸ ok)) le
        rw [suffixEq] at z
        exact Nat.not_lt_of_ge (Nat.le_trans z (Nat.le_max_left _ _)) gt
      exact ⟨j,w,congrArg (mid j w) hr,includeDeep j (deep l j large h)⟩
  have loc (z : Nat × G) (t : X z.1) : Y (p z).1 ∧ f (x z) = mid (p z).1 (p z).2 m := by
    obtain ⟨j,w,h,y⟩ := step (x z) z.1 z.2 t (ex z)
    unfold p
    rw [h]
    exact ⟨y,rfl⟩
  obtain ⟨k,limit⟩ := boundBox (fun i _ g => (p (i,g)).1) n 0
  have map : Labels X (fun j => Y j ∧ j ≤ k) p := by
    refine ⟨fun z t => ⟨(loc z t).1,limit _ 0 _ (bd _ t) (Nat.le_refl _)⟩,?_⟩
    intro z w u v eq
    have e := (loc z u).2
    rw [eq] at e
    have same := hf.1 (e.trans (loc w v).2.symm)
    have outEq := (ex z).symm.trans ((congrArg out same).trans (ex w))
    exact congrArg source outEq
  obtain ⟨a,into,inj⟩ := (cancel ⟨n,bd⟩ ⟨k,fun _ t => t.2⟩ map).1
  exact ⟨a,fun i t => (into i t).1,inj⟩

theorem hallNecessary (c : Law P q A) (nw : ¬ Grid.Wide P) (om : Gaps A)
    (cm : HasCM (prod P q A)) : Hall P A := by
  obtain ⟨_,k,_,small⟩ := Grid.narrow nw
  have bounded : ∃ b, ∀ j, (¬ Hit A j) → j ≤ b := by
    apply uniformBound (Y := Grid.Deep P) ⟨k,fun j h => Nat.le_of_lt (small j h)⟩
    intro n
    refine demand nw om cm ⟨n,fun _ h => h.1⟩ (fun _ h => h) (B := 0) ?_
    intro t j _ d u
    exact (u.2 ⟨t,j,d,rfl⟩).elim
  obtain ⟨b,bound⟩ := bounded
  rintro X ⟨n,bd⟩
  obtain ⟨B,h⟩ := finiteRare A n b
  refine demand nw om cm ⟨n,bd⟩ (fun _ u => .inl u) (B := B) ?_
  intro t j gt d u
  refine .inr ⟨_,u,?_⟩
  by_cases hit : Hit A j
  · exact manyOfHit c hit t d rfl
  · exact h _ j (bd _ u) (bound j hit) t gt d rfl

end Bi
