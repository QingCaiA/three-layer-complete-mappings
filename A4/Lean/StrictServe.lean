import Rules

namespace Bi.Weave
open Layers Lift Lift.S
open scoped Classical

variable {G : Type} [Grp G] {P : Nat → Nat → Prop} {A : Act G} {I : Nat → Prop}
  {q : Nat → Nat → G} {W : T → Prop} {r : Net G} {d : Nat}

/-- A high target uses its own right operand when available. Otherwise
    it spends the reserved left operand, with a new right column. -/
theorem highTarget [Numbered G] (c : Law P q A) (st : Stock A W) (cs : ClosedSide A I)
    (rich : Grid.Rich P d) (v : Good (prod P q A) W r) (h : Valid P A I d r)
    {i g m} (hi : ¬ I i) (o : ¬ O r (mid i g m)) :
    ∃ a b, Good (prod P q A) W (put r a b (mid i g m)) ∧
      Valid P A I d (put r a b (mid i g m)) ∧
      (¬ R r (mid i g m) → b = mid i g m) ∧
      (R r (mid i g m) → a = mid i Grp.one d) := by
  obtain ⟨n,w⟩ := fresh v
  by_cases used : R r (mid i g m)
  · obtain ⟨k,bd⟩ := cs.1
    obtain ⟨j,big,p⟩ := rich (n+k+i)
    have hj : ¬ I j := fun t => by have := bd j t; omega
    let y := Grp.inv (q d j) * g
    have eq : prod P q A (mid i Grp.one d) (mid j y m) = mid i g m := by
      simp only [prod,ite_eq_left p,Grp.one_mul,y,← Grp.assoc,Grp.mul_inv]
    obtain ⟨al,uniq⟩ := h.2 i g m ⟨hi,o,used⟩
    have br := (w (mid j y m) (Nat.lt_of_lt_of_le (by omega : n < j)
      (Nat.le_max_left _ _))).2.1
    refine ⟨_,_,insert v lm lm ⟨i,g,m,rfl⟩ eq al br o,⟨?_,?_⟩,
      fun no => (no used).elim,fun _ => rfl⟩
    · intro l
      exact stable h.1
        (fun _ _ t e => hi ((mid.inj e).1 ▸ t))
        (fun _ _ t e => hj ((mid.inj e).1 ▸ t))
    apply keepHigh h.2
    · intro t x l u e
      have same := (mid.inj e).1
      subst t
      obtain ⟨rfl,rfl⟩ := uniq x l u
      rfl
    apply highFresh w
    intro t x l e
    have same := (mid.inj e).1
    subst t
    exact ⟨by omega,fun f => (show j ≠ i by omega) (mid.inj f).1⟩
  obtain ⟨t,big,a,p,e,u⟩ := fixSelf c st (cs.2.1 i hi) (n + tag g)
  have eq : prod P q A (useTop t) (mid i g m) = mid i g m := by
    simp only [useTop,prod,ite_eq_left p,e,u,Grp.one_mul]
  have al := (w (useTop t) (show n < tn t by omega)).1
  refine ⟨_,_,insert v (ltTop a) lm ⟨i,g,m,rfl⟩ eq al used o,⟨?_,?_⟩,
    fun _ => rfl,fun z => (used z).elim⟩
  · intro l
    exact stable h.1 (fun _ _ _ e => by cases e) (fun _ _ t e => hi ((mid.inj e).1 ▸ t))
  exact keepHigh h.2 (fun _ _ _ _ e => by cases e) (fun _ _ _ _ e => .inl e)

/-- Choose a fresh source outside the finite protected set. Stabilize
    its left multiplier before drawing a distinct admissible top item. -/
theorem flexTarget [Numbered G] (st : Stock A W) (bi : Bdd I)
    (v : Good (prod P q A) W r) (h : Valid P A I d r)
    {i g m} (hi : Flex A i) (o : ¬ O r (mid i g m)) :
    Can (prod P q A) W (Valid P A I d) r (fun s => O s (mid i g m)) := by
  obtain ⟨n,w⟩ := fresh v
  obtain ⟨k,bd⟩ := bi
  obtain ⟨j,big,reach⟩ := hi (n+k)
  have hj : ¬ I j := fun t => by have := bd j t; omega
  obtain ⟨u,many⟩ := stabilize reach
  obtain ⟨t,gt,a,p,e,b⟩ := st.left _ _ _ many n
  let y := Grp.inv u * g
  have eq : prod P q A (useTop t) (mid j y m) = mid i g m := by
    simp only [useTop,prod,ite_eq_left p,e,b,y,← Grp.assoc,Grp.mul_inv,Grp.one_mul]
  have al := (w (useTop t) gt).1
  have br := (w (mid j y m) (Nat.lt_of_lt_of_le (by omega : n < j)
    (Nat.le_max_left _ _))).2.1
  refine ⟨_,insert v (ltTop a) lm ⟨i,g,m,rfl⟩ eq al br o,⟨?_,?_⟩,grows,_,_,added⟩
  · intro l
    exact stable h.1 (fun _ _ _ e => by cases e) (fun _ _ t e => hj ((mid.inj e).1 ▸ t))
  refine keepHigh h.2 (fun _ _ _ _ e => by cases e) (highFresh w ?_)
  intro s x l u
  have same := (mid.inj u).1
  exact ⟨by omega,fun f => by cases f⟩

end Bi.Weave
