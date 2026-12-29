import Rules

namespace Bi.Weave
open Layers Lift Lift.S
open scoped Classical

variable {G : Type} [Grp G] {P : Nat → Nat → Prop} {A : Act G} {I : Nat → Prop}
  {q : Nat → Nat → G} {W : T → Prop} {r : Net G} {d m i : Nat} {g : G} {f : Chart G}

theorem redeem (st : Stock A W) (repair : Mend P A I)
    (v : Good (prod P q A) W r) (h : Valid P A I d r)
    (p : Plan P A I m f) (hold : Hold I A r m f)
    (u : Need I A i) (o : ¬ O r (mid i g m)) :
    ∃ a b, Good (prod P q A) W (put r a b (mid i g m)) ∧
      Valid P A I d (put r a b (mid i g m)) ∧
      (f i g = none → a = mid i g m) ∧
      ∀ j y, f i g = some (j,y) → b = mid j y m := by
  obtain ⟨n,fr⟩ := fresh v
  rcases p.tok i g u with ⟨hit,e⟩|⟨j,y,ij,e,edge⟩
  · obtain ⟨t,gt,wt,ran,bt,vt⟩ := st.right m hit n
    have eq : prod P q A (mid i g m) (useTop t) = mid i g m := by
      simp only [useTop,prod,ite_eq_left ran,bt,vt,Grp.mul_one]
    refine ⟨_,_,insert v lm (ltTop wt) ⟨_,_,_,rfl⟩ eq ((hold _ _ u o).1 e)
      (fr (useTop t) gt).2.1 o,⟨?_,highLeft u.1 h.2 (by intro _ _ _ _ a; cases a)⟩,fun _ => rfl,?_⟩
    · intro k
      by_cases a : k = m
      · subst k
        exact retain p hold (fun _ _ _ _ _ t => t) (by intro _ _ _ _ _ _ _ b; cases b)
      exact stable h.1 (fun _ _ _ eq => a (mid.inj eq).2.2) (by intro _ _ _ b; cases b)
    · intro j y v
      cases e.symm.trans v
  have free := (hold i g u o).2 j y e
  have use (k w l x) (t : Need I A k) (_ : ¬ O r (mid k w m))
      (b : f k w = some (l,x)) (a' : mid l x m = (mid j y m : S G)) :
      mid k w m = (mid i g m : S G) := by
    cases a'
    obtain ⟨rfl,rfl⟩ := p.inj _ _ _ _ _ _ t u b e
    rfl
  have last (k x) (a : f i g = some (k,x)) : mid j y m = (mid k x m : S G) := by
    cases e.symm.trans a
    rfl

  rcases edge with deep|⟨w,pl,ey⟩
  · obtain ⟨c,md⟩ := repair
    obtain ⟨l,large,z⟩ := deep (n+c+m)
    let x := g * Grp.inv (q l j * y)
    have eq : prod P q A (mid i x l) (mid j y m) = mid i g m := by
      unfold x
      rw [prod,ite_eq_left z,Grp.assoc _ (q _ _),Grp.assoc,Grp.inv_mul,Grp.mul_one]
    have big (a) (b : G) : n < ht (mid a b l) := by simp only [ht]; omega
    refine ⟨_,_,insert v lm lm ⟨_,_,_,rfl⟩ eq (fr _ (big _ _)).1 free o,
      ⟨?_,highRight ij h.2 (fun _ _ _ t b => (t.1 ((mid.inj b).1.symm ▸ u.1)).elim)⟩,
      fun a => (by cases e.symm.trans a),last⟩
    intro k
    by_cases km : k = m
    · subst k
      exact retain p hold (fun _ _ _ _ _ b => by have := (mid.inj b).2.2; omega) use
    by_cases kl : k = l
    · subst k
      obtain ⟨a,ap,s⟩ := md l (by omega) i x
      refine .inl ⟨a,ap,?_⟩
      intro j' y' t _
      refine ⟨?_,?_⟩
      · intro a' b
        have e' := (oldL b).resolve_left (fr _ (big _ _)).1
        cases e'
        exact s t a'
      · intro _ _ _ b
        have e' := (oldR b).resolve_left (fr _ (big _ _)).2.1
        have := (mid.inj e').2.2
        omega
    exact stable h.1 (fun _ _ _ b => kl (mid.inj b).2.2) (fun _ _ _ b => km (mid.inj b).2.2)
  · obtain ⟨t,gt,wt,dom,at',ut⟩ := st.left i j w pl n
    have eq : prod P q A (useTop t) (mid j y m) = mid i g m := by
      simp only [useTop,prod,ite_eq_left dom,at',ut,ey]
    refine ⟨_,_,insert v (ltTop wt) lm ⟨_,_,_,rfl⟩ eq (fr (useTop t) gt).1 free o,
      ⟨?_,highRight ij h.2 (by intro _ _ _ _ b; cases b)⟩,fun a => (by cases e.symm.trans a),last⟩
    intro k
    by_cases km : k = m
    · subst k
      exact retain p hold (by intro _ _ _ _ _ b; cases b) use
    exact stable h.1 (by intro _ _ _ b; cases b) (fun _ _ _ b => km (mid.inj b).2.2)

end Bi.Weave
