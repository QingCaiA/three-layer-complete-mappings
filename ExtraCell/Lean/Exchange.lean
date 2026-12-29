import Core

namespace Bi
open Layers Lift
open scoped Classical

variable {G : Type} {P : Nat → Nat → Prop} {A : Act G}

theorem exchanges (E : Nat → Prop) (slot : Nat → Nat → Nat)
    (inj : ∀ i k a d, slot i k = slot a d → i = a ∧ k = d)
    (fresh : ∀ i k, ¬ E (slot i k)) :
    ∃ s : Nat → Nat → Nat, (∀ k, Function.Bijective (s k)) ∧
      (∀ i k, E i → s k i = slot i k) ∧
      (∀ i k, E (s k i) → slot (s k i) k = i) ∧
      (∀ i k, ¬ E i → ¬ E (s k i) → s k i = i) := by
  let s := fun k i => if E i then slot i k else
    if h : ∃ j, E j ∧ slot j k = i then h.choose else i
  have out (i k) (e : E i) : s k i = slot i k := ite_eq_left e
  have back (i k) (e : E i) : s k (slot i k) = i := by
    have h : ∃ j, E j ∧ slot j k = slot i k := ⟨i,e,rfl⟩
    unfold s
    rw [ite_eq_right (fresh i k),dite_eq_left h]
    exact (inj _ _ _ _ h.choose_spec.2).1
  have pair (i k) (h : ¬ E i) : (E (s k i) ∧ slot (s k i) k = i) ∨ s k i = i := by
    by_cases v : ∃ j, E j ∧ slot j k = i
    · obtain ⟨j,e,rfl⟩ := v
      rw [back j k e]
      exact .inl ⟨e,rfl⟩
    · unfold s
      rw [ite_eq_right h,dite_eq_right v]
      exact .inr rfl
  have inv (k i) : s k (s k i) = i := by
    by_cases e : E i
    · rw [out i k e,back i k e]
    rcases pair i k e with ⟨f,p⟩|p
    · rw [out _ _ f,p]
    · rw [p,p]
  refine ⟨s,fun k => ⟨fun {i j} e => (inv k i).symm.trans
    ((congrArg (s k) e).trans (inv k j)),fun i => ⟨_,inv k i⟩⟩,out,?_,?_⟩
  · exact fun i k h => (out _ _ h).symm.trans (inv k i)
  · exact fun i k e h => (pair i k e).resolve_left fun z => h z.1

variable [Grp G] [Numbered G] {q : Nat → Nat → G}

/-- One multiplier for each right column. Auxiliary columns are
disjoint from the finite part and from one another, across all tables. -/
theorem weights (π : Nat → Nat) (bij : Function.Bijective π) (b : Nat)
    (tail : ∀ j, b < j → π j = j ∧ Hit A j)
    (E : Nat → Prop) (slot : Nat → Nat → Nat)
    (inj : ∀ i k a d, slot i k = slot a d → i = a ∧ k = d)
    (big : ∀ i k, b < slot i k)
    (move : ∀ i k, E i → Reach A i (slot i k)) :
    ∃ y : Nat → G,
      (∀ i, i ≤ b → Reach A i (π i) → ∃ w, Plenty A i (π i) w ∧ w * y (π i) = Grp.one) ∧
      (∀ i k, E i → ∃ w, Plenty A i (slot i k) w ∧ w * y (slot i k) = Grp.one) := by
  let R := fun j i => (i ≤ b ∧ π i = j ∧ Reach A i j) ∨ (E i ∧ ∃ k, slot i k = j)
  have small (i) (hi : i ≤ b) : π i ≤ b := by
    apply Nat.le_of_not_lt
    intro gt
    have e := bij.1 (tail (π i) gt).1
    omega
  have uniq (j i a) (u : R j i) (v : R j a) : i = a := by
    rcases u with ⟨hi,rfl,_⟩|⟨_,k,rfl⟩ <;> rcases v with ⟨ha,z,_⟩|⟨_,d,z⟩
    · exact bij.1 z.symm
    · have := small _ hi
      have := big a d
      omega
    · have := small _ ha
      have := big i k
      omega
    · exact (inj _ _ _ _ z.symm).1
  have one (j) : ∃ y : G, ∀ i, R j i → ∃ w, Plenty A i j w ∧ w * y = Grp.one := by
    by_cases h : ∃ i, R j i
    · obtain ⟨i,t⟩ := h
      have reach : Reach A i j := by
        rcases t with ⟨_,_,r⟩|⟨e,k,rfl⟩
        · exact r
        · exact move i k e
      obtain ⟨w,p⟩ := stabilize reach
      refine ⟨Grp.inv w,fun a u => ?_⟩
      rw [uniq _ _ _ u t]
      exact ⟨w,p,Grp.mul_inv _⟩
    · exact ⟨Grp.one,fun i t => (h ⟨i,t⟩).elim⟩
  exact ⟨fun j => (one j).choose,fun i hi r => (one _).choose_spec i (.inl ⟨hi,rfl,r⟩),
    fun i k e => (one _).choose_spec i (.inr ⟨e,k,rfl⟩)⟩

theorem rewire (c : Law P q A) (h : Grid.Support P)
    (π : Nat → Nat) (bij : Function.Bijective π) (b : Nat)
    (tail : ∀ j, b < j → π j = j ∧ Hit A j)
    (exc : ∀ i, ¬ Edge P A i (π i) → i ≤ b ∧ Flex A i) : Design P A := by
  let E := fun i => ¬ Edge P A i (π i)
  let R := fun z : Nat × Nat => fun j => b < j ∧ (E z.1 → Reach A z.1 j)
  have exist (z) : Unbd id (R z) := by
    intro n
    by_cases e : E z.1
    · obtain ⟨j,t,r⟩ := (exc _ e).2 (n+b)
      exact ⟨j,show n < j by omega,by omega,fun _ => r⟩
    · exact ⟨n+b+1,show n < n+b+1 by omega,by omega,fun u => (e u).elim⟩
  obtain ⟨f,fi,fo⟩ := allocate code codeInjective R exist
  let slot := fun i k => f (i,k)
  have inj (i k a d) (e : slot i k = slot a d) : i = a ∧ k = d := Prod.mk.inj (fi e)
  have big (i k) : b < slot i k := (fo (i,k)).1
  have move (i k) : E i → Reach A i (slot i k) := (fo (i,k)).2
  have fresh (i k) : ¬ E (slot i k) := fun u => Nat.not_lt_of_ge (exc _ u).1 (big i k)
  obtain ⟨s,sb,out,back,fix⟩ := exchanges E slot inj fresh
  obtain ⟨y,normal,special⟩ := weights π bij b tail E slot inj big move
  let use := fun i k => E (s k i) ∨ (¬ E i ∧ i ≤ b ∧ Grid.Deep P (π i))
  let z := fun k i => π (s k i)
  have high (i k) (e : E (s k i)) : b < i := (back i k e) ▸ big (s k i) k
  have labels (i) : ∃ l : Nat → Nat, (∀ k, use i k → P (l k) (z k i)) ∧
      ∀ k d, use i k → use i d → l k = l d → k = d := by
    by_cases le : i ≤ b
    · by_cases deep : Grid.Deep P (π i)
      · obtain ⟨l,u,v⟩ := Grid.pick deep
        refine ⟨l,?_,fun _ _ _ _ e => u e⟩
        intro k use'
        have no : ¬ E (s k i) := fun e => Nat.not_lt_of_ge le (high i k e)
        unfold z
        rw [fix i k (use'.resolve_left no).1 no]
        exact v k
      · exact ⟨id,fun k e => (e.elim (fun a => Nat.not_lt_of_ge le (high i k a))
          (fun a => deep a.2.2)).elim,fun _ _ _ _ v => v⟩
    · have used (k) (e : use i k) := back i k (e.resolve_right fun t => le t.2.1)
      exact ⟨fun k => (h.cols (z k i)).choose,fun k _ => (h.cols _).choose_spec,
        fun k d u v _ => (inj _ _ _ _ ((used k u).trans (used d v).symm)).2⟩
  refine ⟨z,fun i => (labels i).choose,fun i => if i ≤ b then Grp.one else y i,y,use,
    fun k => ⟨fun {_ _} e => (sb k).1 (bij.1 e),?_⟩,
    fun i => (labels i).choose_spec.1,fun i => (labels i).choose_spec.2,?_⟩
  · intro j
    obtain ⟨a,rfl⟩ := bij.2 j
    obtain ⟨i,e⟩ := (sb k).2 a
    exact ⟨i,congrArg π e⟩
  intro i k no
  dsimp only [z]
  by_cases e : E i
  · rw [out i k e,(tail _ (big i k)).1,ite_eq_left (exc i e).1]
    exact special i k e
  rw [fix i k e (fun u => no (.inl u))]
  by_cases le : i ≤ b
  · rw [ite_eq_left le]
    have ed : Edge P A i (π i) := Classical.byContradiction e
    exact normal i le (ed.resolve_left (fun d => no (.inr ⟨e,le,d⟩)))
  · obtain ⟨eq,hit⟩ := tail i (Nat.lt_of_not_ge le)
    rw [eq,ite_eq_right le]
    exact ⟨Grp.one,fixedAbundant c hit,Grp.one_mul _⟩

omit [Numbered G] in
theorem wideDesign (A : Act G) (h : Grid.Support P) (w : Grid.Wide P) : Design P A := by
  obtain ⟨π,l,bij,inj,p⟩ := Route.infiniteRoute h.cols w
  exact ⟨π,l,fun _ => Grp.one,fun _ => Grp.one,fun _ _ => True,bij,fun i k _ => p i k,
    fun i _ _ _ _ e => inj i e,fun _ _ e => (e trivial).elim⟩

end Bi
