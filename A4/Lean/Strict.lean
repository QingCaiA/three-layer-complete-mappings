import Demand
import Core
import Tight

namespace Bi
open Layers Lift Lift.S Lift.Count Demand
open scoped Classical

variable {G : Type} {P : Nat → Nat → Prop} {q : Nat → Nat → G} {A : Act G}

def ManyR (A : Act G) : Prop := ∀ n, ∃ t l, n < A.b t l ∧ A.ran t l

def Strict (P : Nat → Nat → Prop) (A : Act G) : Prop :=
  ∀ X : Nat → Prop, Bdd X → ∀ j, FitsIn X
    (fun k => (Grid.Deep P k ∨ ∃ i, X i ∧ Reach A i k) ∧ k ≠ j)

theorem strictMatch (h : Strict P A) {X : Nat → Prop} (fin : Bdd X) (d : Nat) :
    ∃ f : Nat → Nat, (∀ i, X i → Edge P A i (f i) ∧ f i ≠ d) ∧
    ∀ i j, X i → X j → f i = f j → i = j := by
  apply marriage (R := fun i j => Edge P A i j ∧ j ≠ d) fin
  intro Y sub
  obtain ⟨n,b⟩ := fin
  obtain ⟨f,u,v⟩ := h Y ⟨n,fun i y => b i (sub i y)⟩ d
  refine ⟨f,?_,v⟩
  intro i y
  obtain ⟨e,ne⟩ := u i y
  rcases e with deep|⟨a,p,r⟩
  · exact ⟨i,y,.inl deep,ne⟩
  · exact ⟨a,p,.inr r,ne⟩

theorem strictHall (h : Strict P A) : Hall P A := by
  intro X fin
  obtain ⟨f,u,v⟩ := h X fin 0
  exact ⟨f,fun i x => (u i x).1,v⟩

theorem reserveOne {X Y : Nat → Prop} {w : Nat} (spare : ¬ X w)
    (h : FitsIn (fun i => X i ∨ i = w) Y) (d : Nat) :
    FitsIn X (fun j => Y j ∧ j ≠ d) := by
  obtain ⟨f,u,v⟩ := h
  refine ⟨fun i => Grid.swap (f w) d (f i),?_,
    fun _ _ x y e => v _ _ (.inl x) (.inl y) ((Grid.swapBij _ _).1 e)⟩
  intro i x
  have ne : f i ≠ f w := fun e => spare ((v i w (.inl x) (.inr rfl) e) ▸ x)
  simp only [Grid.swap,ite_eq_right ne]
  by_cases e : f i = d
  · rw [ite_eq_left e]
    exact ⟨u w (.inr rfl),fun z => ne (e.trans z.symm)⟩
  rw [ite_eq_right e]
  exact ⟨u i (.inl x),e⟩

theorem fewR (h : ¬ ManyR A) : ∃ B, ∀ t l, A.ran t l → A.b t l ≤ B := by
  apply Classical.byContradiction
  intro no
  apply h
  intro n
  apply Classical.byContradiction
  intro bad
  exact no ⟨n,fun t l d => Nat.le_of_not_lt fun e => bad ⟨t,l,e,d⟩⟩

theorem fewGaps (h : ¬ ManyR A) : Gaps A := by
  obtain ⟨B,b⟩ := fewR h
  intro n
  exact ⟨max n B + 1,by omega,fun t l d => by have := b t l d; omega⟩

variable [Grp G] [Numbered G]

/- Fix any first index i. On this line, the product permutation has only
   finitely many preimages with small output suffix. A sufficiently late
   middle left operand must therefore spend an actual deep right operand
   in a fresh slice. The pointwise constraint on the bottom is essential. -/
theorem freshDeep (nw : ¬ Grid.Wide P) (bound : ¬ ManyR A)
    {f : S G → S G} (hp : Function.Bijective (fun x => prod P q A x (f x)))
    (fix : ∀ i m n, f (bot i m n) = bot i m n) (i n : Nat) :
    ∃ l j y m, n < m ∧ MissEnd A m ∧ Grid.Deep P j ∧
      f (mid i Grp.one l) = mid j y m := by
  obtain ⟨L,_,deep,_⟩ := Grid.narrow nw
  obtain ⟨B,b⟩ := fewR bound
  let pre := fun z => (hp.2 z).choose
  let out := fun x => prod P q A x (f x)
  have e (z) : out (pre z) = z := (hp.2 z).choose_spec
  obtain ⟨D,bd⟩ := boundBox (fun _ m g => suffix (pre (mid i g m))) 0 (max B n)
  let l := max L D + 1
  let x := mid i (Grp.one (G := G)) l
  have big {g m} (v : out x = mid i g m) : max B n < m := by
    apply Nat.lt_of_not_ge
    intro le
    have r := bd 0 m g (Nat.le_refl _) le
    rw [hp.1 ((e _).trans v.symm)] at r
    change max L D + 1 ≤ D at r
    omega
  have no (r s t) (v : out x = bot r s t) : False := by
    have w : out (bot r s t) = bot r s t := by unfold out; rw [fix]; rfl
    have contra := hp.1 (v.trans w.symm)
    unfold x at contra
    cases contra
  cases h : f x with
  | bot r s t => exact (no r s t (by unfold out; rw [h]; rfl)).elim
  | top r s t =>
    by_cases p : A.ran (r,s,t) l
    · have z := big (g := Grp.one * A.v (r,s,t) l) (m := A.b (r,s,t) l)
        (by unfold out; rw [h]; unfold x; rw [prod,ite_eq_left p])
      exact (Nat.not_lt_of_ge (Nat.le_trans (b _ _ p) (Nat.le_max_left _ _)) z).elim
    · exact (no 0 0 0 (by unfold out; rw [h]; unfold x; rw [prod,ite_eq_right p]; rfl)).elim
  | mid j y m =>
    by_cases p : P l j
    · have z := big (g := Grp.one * q l j * y) (m := m)
        (by unfold out; rw [h]; unfold x; rw [prod,ite_eq_left p])
      refine ⟨l,j,y,m,by omega,?_,deep l j (by unfold l; omega) p,h⟩
      intro t s d
      have := b t s d
      omega
    · exact (no 0 0 0 (by unfold out; rw [h]; unfold x; rw [prod,ite_eq_right p]; rfl)).elim


/- Adaptation of Demand.demand. Select the slice via freshDeep instead of
   choosing an arbitrary gap. The unused tagged cell counts even if Y is
   infinite, by retaining its column in a bounded truncation of Y. -/
theorem strictDemand (nw : ¬ Grid.Wide P) (bound : ¬ ManyR A)
    (cm : Compact.Tight (prod P q A)) {X Y : Nat → Prop} (fin : Bdd X)
    (includeDeep : ∀ j, Grid.Deep P j → Y j)
    {B : Nat} (late : ∀ t j, B < tn t → A.dom t j → X (A.a t j) → Y j)
    (d : Nat) : FitsIn X (fun j => Y j ∧ j ≠ d) := by
  obtain ⟨L,_,deep,_⟩ := Grid.narrow nw
  obtain ⟨n,bd⟩ := fin
  obtain ⟨f,hf,hp,fix⟩ := cm
  let out := fun x => prod P q A x (f x)
  obtain ⟨D,smallMid⟩ := boundBox (fun i l v => suffix (out (mid i v l))) n L
  obtain ⟨K,smallTop⟩ := shortTop out B
  obtain ⟨l,j₀,y,m,gt,gap,dj,free⟩ := freshDeep nw bound hp fix (n+1) (max D K)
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
  have map : Labels X (fun j => Y j ∧ j ≤ max k j₀) p := by
    refine ⟨fun z t => ⟨(loc z t).1,Nat.le_trans (limit _ 0 _ (bd _ t) (Nat.le_refl _)) (Nat.le_max_left _ _)⟩,?_⟩
    intro z w u v eq
    have e := (loc z u).2
    rw [eq] at e
    have same := hf.1 (e.trans (loc w v).2.symm)
    have outEq := (ex z).symm.trans ((congrArg out same).trans (ex w))
    exact congrArg source outEq
  have fresh (z : Nat × G) (a : X z.1) : p z ≠ (j₀,y) := by
    intro eq
    have v := (loc z a).2
    rw [eq] at v
    have u := ex z
    rw [hf.1 (v.trans free.symm)] at u
    unfold out at u
    rw [free,prod] at u
    split at u
    · have w := (mid.inj u).1
      have := bd _ a
      omega
    · cases u
  have more := (cancel ⟨n,bd⟩ ⟨max k j₀,fun _ t => t.2⟩ map).2 (j₀,y)
    ⟨includeDeep j₀ dj,Nat.le_max_right _ _⟩ fresh (n+1)
  obtain ⟨a,into,inj⟩ := reserveOne (fun z => Nat.not_succ_le_self n (bd _ z)) more d
  exact ⟨a,fun i t => ⟨(into i t).1.1,(into i t).2⟩,inj⟩

theorem strictNecessary (c : Law P q A) (nw : ¬ Grid.Wide P) (bound : ¬ ManyR A)
    (cm : Compact.Tight (prod P q A)) : Strict P A := by
  obtain ⟨f,hf,hp,fix⟩ := cm
  have h := hallNecessary c nw (fewGaps bound) ⟨f,hf,hp⟩
  obtain ⟨b,miss⟩ := boundedMiss nw h
  rintro X ⟨n,bd⟩ d
  obtain ⟨B,rare⟩ := finiteRare A n b
  refine strictDemand nw bound ⟨f,hf,hp,fix⟩ ⟨n,bd⟩ (fun _ u => .inl u) (B := B) ?_ d
  intro t j gt dom x
  refine .inr ⟨_,x,?_⟩
  by_cases hit : Hit A j
  · exact manyOfHit c hit t dom rfl
  · exact rare _ j (bd _ x) (miss j hit) t gt dom rfl

end Bi
