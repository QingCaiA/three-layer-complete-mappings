import Strict

namespace Bi
open Layers Lift Lift.S Lift.Count Demand
open scoped Classical

def Loose {G : Type} (p : S G → S G → S G) :=
  ∃ f : S G → S G, Function.Injective f ∧
    (∀ i g m, ∃ x, p x (f x) = mid i g m) ∧
    (∀ i g m, ∃ j y k, p (mid i g m) (f (mid i g m)) = mid j y k) ∧
    ∀ i g m x y, p x (f x) = mid i g m → p y (f y) = mid i g m → x = y

variable {G : Type} [Grp G] [Numbered G] {P : Nat → Nat → Prop}
  {q : Nat → Nat → G} {A : Act G}

/- Only the uniqueness of the preimages of middle outputs is needed
   to bound late left operands. No hypothesis on bottom outputs occurs. -/
private theorem looseDeep (nw : ¬ Grid.Wide P) (bound : ¬ ManyR A)
    {f : S G → S G}
    (onto : ∀ i g m, ∃ x, prod P q A x (f x) = mid i g m)
    (stay : ∀ i g m, ∃ j y k, prod P q A (mid i g m) (f (mid i g m)) = mid j y k)
    (uniq : ∀ i g m x y, prod P q A x (f x) = mid i g m →
      prod P q A y (f y) = mid i g m → x = y) (i n : Nat) :
    ∃ l j y m, n < m ∧ MissEnd A m ∧ Grid.Deep P j ∧
      f (mid i Grp.one l) = mid j y m := by
  obtain ⟨L,_,deep,_⟩ := Grid.narrow nw
  obtain ⟨B,b⟩ := fewR bound
  let pre := fun g m => (onto i g m).choose
  let out := fun x => prod P q A x (f x)
  have e (g m) : out (pre g m) = mid i g m := (onto i g m).choose_spec
  obtain ⟨D,bd⟩ := boundBox (fun _ m g => suffix (pre g m)) 0 (max B n)
  let l := max L D + 1
  let x := mid i (Grp.one (G := G)) l
  have big {g m} (v : out x = mid i g m) : max B n < m := by
    apply Nat.lt_of_not_ge
    intro le
    have r := bd 0 m g (Nat.le_refl _) le
    rw [uniq i g m _ x (e g m) v] at r
    change max L D + 1 ≤ D at r
    omega
  have no (r s t) (v : out x = bot r s t) : False := by
    obtain ⟨_,_,_,a⟩ := stay i Grp.one l
    cases v.symm.trans a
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


/- One slice argument simultaneously covers arbitrary gaps and the
   stronger conclusion in the case of finite right image. -/
theorem looseDemand (nw : ¬ Grid.Wide P) (om : Gaps A) (cm : Loose (prod P q A))
    {X Y : Nat → Prop} (fin : Bdd X) (includeDeep : ∀ j, Grid.Deep P j → Y j)
    {B : Nat} (late : ∀ t j, B < tn t → A.dom t j → X (A.a t j) → Y j) :
    FitsIn X Y ∧ (¬ ManyR A → ∀ d, FitsIn X (fun j => Y j ∧ j ≠ d)) := by
  obtain ⟨L,_,deep,_⟩ := Grid.narrow nw
  obtain ⟨n,bd⟩ := fin
  obtain ⟨f,hf,onto,stay,uniq⟩ := cm
  let out := fun x => prod P q A x (f x)
  obtain ⟨D,smallMid⟩ := boundBox (fun i l v => suffix (out (mid i v l))) n L
  obtain ⟨K,smallTop⟩ := shortTop out B
  have slice : ∃ m, max D K < m ∧ MissEnd A m ∧
      (¬ ManyR A → ∃ l j y, Grid.Deep P j ∧ f (mid (n+1) Grp.one l) = mid j y m) := by
    by_cases h : ManyR A
    · obtain ⟨m,b,e⟩ := om (max D K)
      exact ⟨m,b,e,fun bad => (bad h).elim⟩
    obtain ⟨l,j,y,m,gt,gap,dj,free⟩ := looseDeep nw h onto stay uniq (n+1) (max D K)
    exact ⟨m,gt,gap,fun _ => ⟨l,j,y,dj,free⟩⟩
  obtain ⟨m,gt,gap,spare⟩ := slice
  let x := fun z : Nat × G => (onto z.1 z.2 m).choose
  have ex (z) : out (x z) = mid z.1 z.2 m := (onto _ _ _).choose_spec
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

  have map (j₀ : Nat) : Labels X (fun j => Y j ∧ j ≤ max k j₀) p := by
    refine ⟨fun z t => ⟨(loc z t).1,Nat.le_trans (limit _ 0 _ (bd _ t) (Nat.le_refl _)) (Nat.le_max_left _ _)⟩,?_⟩
    intro z w u v eq
    have e := (loc z u).2
    rw [eq] at e
    have same := hf (e.trans (loc w v).2.symm)
    have outEq := (ex z).symm.trans ((congrArg out same).trans (ex w))
    exact congrArg source outEq

  constructor
  · obtain ⟨a,into,inj⟩ := (cancel ⟨n,bd⟩ ⟨max k 0,fun _ t => t.2⟩ (map 0)).1
    exact ⟨a,fun i t => (into i t).1,inj⟩
  intro few d
  obtain ⟨l,j₀,y,dj,free⟩ := spare few
  have fresh (z : Nat × G) (a : X z.1) : p z ≠ (j₀,y) := by
    intro eq
    have v := (loc z a).2
    rw [eq] at v
    have u := ex z
    rw [hf (v.trans free.symm)] at u
    unfold out at u
    rw [free,prod] at u
    split at u
    · have w := (mid.inj u).1
      have := bd _ a
      omega
    · cases u
  have more := (cancel ⟨n,bd⟩ ⟨max k j₀,fun _ t => t.2⟩ (map j₀)).2 (j₀,y)
    ⟨includeDeep j₀ dj,Nat.le_max_right _ _⟩ fresh (n+1)
  obtain ⟨a,into,inj⟩ := reserveOne (fun z => Nat.not_succ_le_self n (bd _ z)) more d
  exact ⟨a,fun i t => ⟨(into i t).1.1,(into i t).2⟩,inj⟩

theorem looseNecessary (c : Law P q A) (nw : ¬ Grid.Wide P) (om : Gaps A)
    (cm : Loose (prod P q A)) :
    Hall P A ∧ (¬ ManyR A → Strict P A) := by
  obtain ⟨_,k,_,small⟩ := Grid.narrow nw
  have bounded : ∃ b, ∀ j, (¬ Hit A j) → j ≤ b := by
    apply uniformBound (Y := Grid.Deep P) ⟨k,fun j h => Nat.le_of_lt (small j h)⟩
    intro n
    refine (looseDemand nw om cm ⟨n,fun _ h => h.1⟩ (fun _ h => h) (B := 0) ?_).1
    intro t j _ d u
    exact (u.2 ⟨t,j,d,rfl⟩).elim
  obtain ⟨b,bound⟩ := bounded
  have both (X : Nat → Prop) (fin : Bdd X) :
      FitsIn X (fun j => Grid.Deep P j ∨ ∃ i, X i ∧ Reach A i j) ∧
      (¬ ManyR A → ∀ d, FitsIn X (fun j => (Grid.Deep P j ∨ ∃ i, X i ∧ Reach A i j) ∧ j ≠ d)) := by
    obtain ⟨n,bd⟩ := fin
    obtain ⟨B,h⟩ := finiteRare A n b
    refine looseDemand nw om cm ⟨n,bd⟩ (fun _ u => .inl u) (B := B) ?_
    intro t j gt d u
    refine .inr ⟨_,u,?_⟩
    by_cases hit : Hit A j
    · exact manyOfHit c hit t d rfl
    · exact h _ j (bd _ u) (bound j hit) t gt d rfl
  exact ⟨fun X fin => (both X fin).1,fun few X fin => (both X fin).2 few⟩

theorem looseHall (c : Law P q A) (nw : ¬ Grid.Wide P) (om : Gaps A)
    (cm : Loose (prod P q A)) : Hall P A :=
  (looseNecessary c nw om cm).1

theorem looseStrict (c : Law P q A) (nw : ¬ Grid.Wide P) (bound : ¬ ManyR A)
    (cm : Loose (prod P q A)) : Strict P A :=
  (looseNecessary c nw (fewGaps bound) cm).2 bound

end Bi
