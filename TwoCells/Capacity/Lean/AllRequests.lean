import Redeem
import MirrorPlans
import StrictServe
import MirrorChain

namespace Bi.Weave
open Layers Lift Lift.S
open scoped Classical

variable {G : Type} [Grp G] {P : Nat → Nat → Prop} {A : Act G} {I : Nat → Prop}
  {q : Nat → Nat → G} {W : T → Prop} {r : Net G} {d m i : Nat} {g : G} {f : Chart G}

theorem keepUsed {a b z : S G} (h : High I d r)
    (safeL : ∀ i g m, Injury I r i g m → mid i Grp.one d = a → mid i g m = z)
    (safeR : ∀ i g m, ¬ I i → ¬ O r (mid i g m) → mid i g m = b → mid i g m = z ∨
      (¬ L r (mid i Grp.one d) ∧ mid i Grp.one d ≠ a ∧ ∀ y k, ¬ R r (mid i y k))) :
    High I d (put r a b z) := by
  intro i g m w
  have splitCase (y k) (u : Injury I (put r a b z) i y k) :
      Injury I r i y k ∨ (mid i y k = b ∧ ¬ L r (mid i Grp.one d) ∧
        mid i Grp.one d ≠ a ∧ ∀ x l, ¬ R r (mid i x l)) := by
    obtain ⟨no,ne⟩ := pending u.2.1
    rcases oldR u.2.2 with v|e
    · exact .inl ⟨u.1,no,v⟩
    exact .inr ⟨e,(safeR i y k u.1 no e).resolve_left ne⟩
  rcases splitCase g m w with old|⟨eq,free,ne,none⟩
  · refine ⟨fun t => (oldL t).elim (h i g m old).1
      (fun e => (pending w.2.1).2 (safeL i g m old e)),?_⟩
    intro y k u
    rcases splitCase y k u with v|⟨_,_,_,no⟩
    · exact (h i g m old).2 y k v
    exact (no _ _ old.2.2).elim
  refine ⟨fun t => (oldL t).elim free ne,?_⟩
  intro y k u
  rcases splitCase y k u with v|⟨e,_⟩
  · exact (none _ _ v.2.2).elim
  exact (mid.inj (eq.trans e.symm)).2


structure Setup (P : Nat → Nat → Prop) (q : Nat → Nat → G) (A : Act G)
    (W : T → Prop) (I : Nat → Prop) (d : Nat) : Prop where
  sup : Grid.Support P
  law : Law P q A
  st : Stock A W
  cs : ClosedSide A I
  rich : Grid.Rich P d
  repair : Mend P A I
  near : ∀ l, ∃ j, I j ∧ P l j
  room : ∀ n, ∃ m, n < m ∧ Room P A I m

variable [Numbered G]

theorem output (s : Setup P q A W I d) (v : Good (prod P q A) W r)
    (h : Valid P A I d r) (i : Nat) (g : G) (m : Nat) :
    Can (prod P q A) W (Valid P A I d) r (fun t => O t (mid i g m)) := by
  by_cases o : O r (mid i g m)
  · exact done v h o
  by_cases u : I i
  · by_cases t : Flex A i
    · exact flexTarget s.st s.cs.1 v h t o
    rcases h.1 m with ⟨f,p,k⟩|a
    · obtain ⟨_,_,vg,vh,_⟩ := redeem s.st s.repair v h p k ⟨u,t⟩ o
      exact ⟨_,vg,vh,grows,_,_,added⟩
    exact (o (a i g u)).elim
  obtain ⟨_,_,vg,vh,_⟩ := highTarget s.law s.st s.cs s.rich v h u o
  exact ⟨_,vg,vh,grows,_,_,added⟩

theorem right (s : Setup P q A W I d) (v : Good (prod P q A) W r)
    (h : Valid P A I d r) (j : Nat) (y : G) (m : Nat) :
    Can (prod P q A) W (Valid P A I d) r (fun t => R t (mid j y m)) := by
  by_cases used : R r (mid j y m)
  · exact done v h used
  by_cases self : ¬ I j ∧ ¬ O r (mid j y m)
  · obtain ⟨a,b,vg,vh,eq,_⟩ := highTarget s.law s.st s.cs s.rich v h self.1 self.2
    rw [eq used] at vg vh
    exact ⟨_,vg,vh,grows,_,_,added⟩
  by_cases protect : ∃ f, Plan P A I m f ∧ Hold I A r m f ∧
      ∃ i g, Need I A i ∧ ¬ O r (mid i g m) ∧ f i g = some (j,y)
  · obtain ⟨f,p,k,i,g,u,o,e⟩ := protect
    obtain ⟨a,b,vg,vh,_,eq⟩ := redeem s.st s.repair v h p k u o
    rw [eq _ _ e] at vg vh
    exact ⟨_,vg,vh,grows,_,_,added⟩
  obtain ⟨n,fr⟩ := fresh v
  obtain ⟨b,bd⟩ := s.cs.1
  let i := n+b+1
  have hi : ¬ I i := fun e => by have := bd i e; unfold i at *; omega
  have big (g : G) l : n < ht (mid i g l) := by simp only [ht,i]; omega
  obtain ⟨l,t⟩ := s.sup.cols j
  have eq : prod P q A (mid i Grp.one l) (mid j y m) = mid i (q l j * y) m := by
    simp [prod,t,Grp.one_mul]
  refine ⟨_,insert v lm lm ⟨_,_,_,rfl⟩ eq (fr _ (big _ _)).1 used
    (fr _ (big _ _)).2.2,⟨?_,?_⟩,grows,_,_,added⟩
  · intro k
    by_cases km : k = m
    · subst k
      rcases h.1 m with ⟨f,p,w⟩|all
      · apply retain p w
        · exact fun _ _ u _ _ a => (hi ((mid.inj a).1 ▸ u.1)).elim
        intro x g j' y' u o t a
        cases a
        exact (protect ⟨f,p,w,x,g,u,o,t⟩).elim
      refine .inr ?_
      intro x g u
      obtain ⟨a,b,t⟩ := all x g u
      exact ⟨a,b,.inl t⟩
    exact stable h.1 (fun _ _ u a => hi ((mid.inj a).1 ▸ u))
      (fun _ _ _ e => km (mid.inj e).2.2)
  apply keepUsed h.2
  · intro x g k u a
    have e := (mid.inj a).1
    subst x
    exact ((fr _ (big _ _)).2.1 u.2.2).elim
  intro x g k u no e
  cases e
  exact (self ⟨u,no⟩).elim

theorem left (s : Setup P q A W I d) (v : Good (prod P q A) W r)
    (h : Valid P A I d r) (i : Nat) (x : G) (l : Nat) :
    Can (prod P q A) W (Valid P A I d) r (fun t => L t (mid i x l)) := by
  by_cases used : L r (mid i x l)
  · exact done v h used
  by_cases protect : ∃ f, Plan P A I l f ∧ Hold I A r l f ∧
      Need I A i ∧ ¬ O r (mid i x l) ∧ f i x = none
  · obtain ⟨f,p,k,u,o,e⟩ := protect
    obtain ⟨a,b,vg,vh,eq,_⟩ := redeem s.st s.repair v h p k u o
    rw [eq e] at vg vh
    exact ⟨_,vg,vh,grows,_,_,added⟩
  by_cases hurt : ∃ g m, Injury I r i g m ∧ x = Grp.one ∧ l = d
  · obtain ⟨g,m,inj,rfl,rfl⟩ := hurt
    obtain ⟨a,b,vg,vh,_,eq⟩ := highTarget s.law s.st s.cs s.rich v h inj.1 inj.2.1
    rw [eq inj.2.2] at vg vh
    exact ⟨_,vg,vh,grows,_,_,added⟩
  obtain ⟨n,fr⟩ := fresh v
  obtain ⟨m,gt,room⟩ := s.room (n+l)
  obtain ⟨j,u,t⟩ := s.near l
  obtain ⟨f,p,avoid⟩ := room j u
  have big i (g : G) : n < ht (mid i g m) := by simp only [ht]; omega
  have eq : prod P q A (mid i x l) (mid j Grp.one m) = mid i (x * q l j) m := by
    simp [prod,t,Grp.mul_one]
  refine ⟨_,insert v lm lm ⟨_,_,_,rfl⟩ eq used (fr _ (big _ _)).2.1
    (fr _ (big _ _)).2.2,⟨?_,highRight u h.2 ?_⟩,grows,_,_,added⟩
  · intro k
    by_cases km : k = m
    · subst k
      refine .inl ⟨f,p,?_⟩
      intro a g w _
      constructor
      · intro _ b
        have z := (oldL b).resolve_left (fr _ (big _ _)).1
        have := (mid.inj z).2.2
        omega
      intro j' y e b
      have z := (oldR b).resolve_left (fr _ (big _ _)).2.1
      cases z
      exact avoid a g _ w e
    by_cases kl : k = l
    · subst k
      rcases h.1 l with ⟨b,p',w⟩|all
      · apply retain p' w
        · intro a g v' o e z
          cases z
          exact (protect ⟨b,p',w,v',o,e⟩).elim
        exact fun _ _ _ _ _ _ _ z => (km (mid.inj z).2.2).elim
      refine .inr ?_
      intro a g e
      obtain ⟨a,b,t⟩ := all a g e
      exact ⟨a,b,.inl t⟩
    exact stable h.1 (fun _ _ _ e => kl (mid.inj e).2.2) (fun _ _ _ e => km (mid.inj e).2.2)
  · intro k g m' e z
    obtain ⟨ki,w,ld⟩ := mid.inj z
    subst k
    exact (hurt ⟨g,m',e,w.symm,ld.symm⟩).elim

theorem extend (s : Setup P q A W I d) (v : Good (prod P q A) W r)
    (h : Valid P A I d r) : Compact.Tight (prod P q A) :=
  chain s.st.spare v h (left s) (right s) (output s)

end Bi.Weave
