import FloorSparse
import GuardLow
import StrictCore

namespace Bi.Weave
open Layers Lift Lift.S
open scoped Classical
noncomputable section

variable {G : Type} [Grp G] {P : Nat → Nat → Prop} {q : Nat → Nat → G}
    {A : Act G} {I J : Nat → Prop}

private def patchOne (d : Nat) (C : Nat → G → Prop) : Chart G :=
  fun i g => if C i g then some (d,Grp.one) else none

private theorem patchPlan {d m : Nat} (deep : Grid.Deep P d) (inc : I d)
    (hit : ¬ MissEnd A m) (C : Nat → G → Prop)
    (thin : ∀ i g k w, C i g → C k w → i = k ∧ g = w) :
    Plan P A I m (patchOne d C) := by
  constructor
  · intro i g _
    by_cases a : C i g
    · exact .inr ⟨d,Grp.one,inc,ite_eq_left a,.inl deep⟩
    · exact .inl ⟨hit,ite_eq_right a⟩
  · intro i g k w j y _ _ e f
    apply thin
    · exact Classical.byContradiction fun no => by simp [patchOne,no] at e
    · exact Classical.byContradiction fun no => by simp [patchOne,no] at f

theorem boxMend (h : Grid.Support P) (nw : ¬ Grid.Wide P) (bj : Bdd J)
    (hj : ∀ m, ¬ J m → ¬ MissEnd A m) (di : ∀ j, Grid.Deep P j → I j) : Mend P A I := by
  obtain ⟨d,p⟩ := deepExists h nw
  obtain ⟨b,u⟩ := bj
  refine ⟨b,?_⟩
  intro m big k x
  have hit := hj m (fun t => Nat.not_lt_of_ge (u m t) big)
  let C := fun i g => i = k ∧ g = x
  refine ⟨patchOne d C,patchPlan p (di d p) hit C ?_,?_⟩
  · rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  · intro _
    simp [patchOne,C]

private theorem midLeft {i j m l : Nat} {g x : G} {v : S G}
    (e : prod P q A (mid j x l) v = mid i g m) : j = i := by
  cases v <;> simp only [prod,base] at e <;> first | cases e | split at e <;> simp at e <;> exact e.1

private theorem midRight {i j m l : Nat} {g x : G} {u : S G}
    (e : prod P q A u (mid j x l) = mid i g m) : l = m := by
  cases u <;> simp only [prod,base] at e <;> first | cases e | split at e <;> simp at e <;> exact e.2.2

theorem boxStart [Numbered G] (h : Grid.Support P) (c : Law P q A) (nw : ¬ Grid.Wide P)
    (bi : Bdd I) (bj : Bdd J)
    (_hi : ∀ i, ¬ I i → Hit A i) (hj : ∀ m, ¬ J m → ¬ MissEnd A m)
    (di : ∀ j, Grid.Deep P j → I j) (_dj : ∀ l, Grid.Rich P l → J l)
    (s : SparseBox P q A I J) :
    ∃ W d r, Stock A W ∧ Grid.Rich P d ∧ Good (prod P q A) W r ∧ Valid P A I d r := by
  obtain ⟨d,rich⟩ := deepExists (Compact.Transpose.supports h) (fun e => nw (Mirror.wide.mp e))
  obtain ⟨a,deep⟩ := deepExists h nw
  obtain ⟨U,V,ui,vi,eq,thinL,thinR⟩ := s
  let r : Net G := fun x y z =>
    ∃ i g m, (I i ∧ J m) ∧ U i g m = x ∧ V i g m = y ∧ mid i g m = z
  obtain ⟨n,bn⟩ := bi
  obtain ⟨k,bk⟩ := bj
  obtain ⟨b,hb⟩ := Count.boundBox (fun i m g =>
    max (ht (U i g m)) (max (ht (V i g m)) (ht (mid i g m)))) n k
  have bd : ∀ ⦃x y z⦄, r x y z → ht x ≤ b ∧ ht y ≤ b ∧ ht z ≤ b := by
    rintro _ _ _ ⟨i,g,m,u,rfl,rfl,rfl⟩
    have e := hb i m g (bn _ u.1) (bk _ u.2)
    omega
  obtain ⟨W,st,res⟩ := stock c b
  have legal (x : S G) (e : ht x ≤ b) : Legal W x := by
    rintro t rfl
    exact res t e
  have gl (i g m) (e : L r (mid i g m)) :
      I i ∧ Window.Covers (fun j t => I j ∧ J t) U (mid i g m) := by
    obtain ⟨_,_,j,y,t,v,w,_⟩ := e
    have p := eq j y t v.1 v.2
    rw [w] at p
    exact ⟨(midLeft p).symm ▸ v.1,j,y,t,v,w⟩
  have gr (i g m) (e : R r (mid i g m)) :
      J m ∧ Window.Covers (fun j t => I j ∧ J t) V (mid i g m) := by
    obtain ⟨_,_,j,y,t,v,_,w,_⟩ := e
    have p := eq j y t v.1 v.2
    rw [w] at p
    exact ⟨(midRight p).symm ▸ v.2,j,y,t,v,w⟩
  refine ⟨W,d,r,st,rich,⟨⟨b,bd⟩,?_,?_,?_,?_⟩,?_,?_⟩
  · intro x y z w
    obtain ⟨p,t,_⟩ := bd w
    refine ⟨legal x p,legal y t,?_⟩
    obtain ⟨i,g,m,u,rfl,rfl,rfl⟩ := w
    exact ⟨⟨i,g,m,rfl⟩,eq i g m u.1 u.2⟩
  · rintro _ _ _ _ _ ⟨i,g,m,u,e,rfl,rfl⟩ ⟨j,y,t,v,w,rfl,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := ui u v (e.trans w.symm)
    rfl
  · rintro _ _ _ _ _ ⟨i,g,m,u,rfl,e,rfl⟩ ⟨j,y,t,v,rfl,w,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := vi u v (e.trans w.symm)
    rfl
  · rintro _ _ _ _ _ ⟨i,g,m,u,rfl,rfl,e⟩ ⟨j,y,t,v,rfl,rfl,w⟩
    obtain ⟨rfl,rfl,rfl⟩ := mid.inj (e.trans w.symm)
    exact ⟨rfl,rfl⟩
  · intro m
    by_cases inside : J m
    · exact .inr fun i g small => ⟨_,_,i,g,m,⟨small,inside⟩,rfl,rfl,rfl⟩
    let C := fun i g => L r (mid i g m)
    have thin (i g j y) (x : C i g) (z : C j y) : i = j ∧ g = y :=
      thinL m inside _ _ _ _ (gl i g m x).2 (gl j y m z).2
    refine .inl ⟨patchOne a C,patchPlan deep (di a deep) (hj m inside) C thin,?_⟩
    intro i g _ _
    constructor
    · intro e w
      have t : C i g := w
      simp [patchOne,t] at e
    · exact fun j y _ w => inside (gr j y m w).1
  · intro i g m inj
    refine ⟨fun w => inj.1 (gl i Grp.one d w).1,?_⟩
    intro y t j
    exact thinR i inj.1 _ _ _ _ (gr i g m inj.2.2).2 (gr i y t j.2.2).2

end
end Bi.Weave
