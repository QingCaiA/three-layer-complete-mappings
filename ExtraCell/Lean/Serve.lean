import PoolPlan

namespace Bi
open Layers Lift Lift.S
open scoped Classical

variable {G : Type} [Grp G] {P : Nat → Nat → Prop} {q : Nat → Nat → G} {A : Act G}

private theorem fillServe
    (cnt : ∃ num : G → Nat, Function.Injective num)
    {l r : Requests G} (li : Unique l) (ls : LeftShape l) (ri : Unique r) (rs : RightShape r)
    (sur : ∀ j y m, Taken r (mid j y m))
    (eq : ∀ i g m, prod P q A (l i g m) (r i g m) = mid i g m) :
    HasCM (prod P q A) := by
  obtain ⟨L,hl,ml,tl⟩ := fillLeft cnt li ls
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

private theorem fixRow (c : Law P q A) (i : Nat) :
    ∃ r, Hit A i → ∀ k, A.dom (r,k,0) i ∧ A.a (r,k,0) i = i ∧ A.u (r,k,0) i = Grp.one := by
  by_cases h : Hit A i
  case neg => exact ⟨0,fun t => (h t).elim⟩
  obtain ⟨s,j,d,rfl⟩ := h
  refine ⟨s.1,?_⟩
  intro _ k
  let t : T := (s.1,k,0)
  have d' : A.dom (mulT t s) j := d
  obtain ⟨a,u⟩ := c.left t s j d'
  refine ⟨((c.ld _ _ _).mp d').2,a.symm,?_⟩
  change A.u s j = _ at u
  calc
    _ = A.u t (A.a s j) * A.u s j * Grp.inv (A.u s j) := by
      rw [Grp.assoc,Grp.mul_inv,Grp.mul_one]
    _ = Grp.one := by rw [← u,Grp.mul_inv]

/-- The two top factors share their first coordinate. Equality of their
last images then forces equality of the right multipliers at this row. -/
theorem sameMultiplier (c : Law P q A) (l : Nat) {t s : T}
    (eq : t.1 = s.1) (r : A.ran s l) (b : A.b t l = A.b s l) :
    A.v s l = A.v t l := by
  have prodEq : mulT t s = s := Prod.ext eq rfl
  have k := (c.right t s l (by rw [prodEq]; exact r)).2
  rw [prodEq,b] at k
  have h := (c.right s s l r).2
  change A.v s l = A.v s l * A.v s (A.b s l) at h
  have one : A.v s (A.b s l) = Grp.one := by
    calc
      _ = Grp.inv (A.v s l) * (A.v s l * A.v s (A.b s l)) := by
        rw [← Grp.assoc,Grp.inv_mul,Grp.one_mul]
      _ = Grp.one := by rw [← h,Grp.inv_mul]
  rw [one,Grp.mul_one] at k
  exact k

private theorem cancelR {x y v : G} (e : x * v = y * v) : x = y := by
  have k := congrArg (fun z => z * Grp.inv v) e
  simpa only [Grp.assoc,Grp.mul_inv,Grp.mul_one] using k



/-- Each reserved first index i uses at most one middle left operand.
All other indices use the permutation of rows. In a non-rich row,
the tag of the right top operand is encoded in the second coordinate
so that all tags at the same (i,m) have the same right multiplier. -/
theorem serve [Numbered G] (c : Law P q A) (h : Grid.Support P) (p : Reserve P q A) :
    HasCM (prod P q A) := by
  obtain ⟨C,d,π,J,Y,hit,bij,fixed,onC,onRich,inj,sur⟩ := p
  let r := fun i => (fixRow c i).choose
  let key := fun i (g : G) m => code (i,code (tag g,m))
  let l := fun i g m => (h.cols (J i g m)).choose
  let V := fun i m => A.v (2*code (i,m),0,0) (π m)
  let U := fun i m => if Grid.Rich P (π m) then (Grp.one : G) else Grp.inv (V i m)
  let X := fun i g m => if C i then g * Grp.inv (q (l i g m) (J i g m) * Y i g m)
    else g * U i m
  let Z := fun i g m => if C i then l i g m else π m
  let L : Requests G := fun i g m =>
    if C i ∧ ¬ (d i = m ∧ g = Grp.one) then top (r i) (key i g m) 0
    else mid i (X i g m) (Z i g m)
  let R : Requests G := fun i g m =>
    if C i ∨ Grid.Rich P (π m) then mid (J i g m) (Y i g m) m
    else top (2*code (i,m)) (tag g) 0
  refine fillServe (l := L) (r := R) ⟨tag,tagInj⟩ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i g m k z n e
    unfold L at e
    split at e <;> split at e
    · have t := codeInjective (top.inj e).2.1
      have u := codeInjective (congrArg Prod.snd t)
      exact ⟨congrArg Prod.fst t,tagInj (congrArg Prod.fst u),congrArg Prod.snd u⟩
    · cases e
    · cases e
    · rename_i a b
      obtain ⟨rfl,f,w⟩ := mid.inj e
      by_cases u : C i
      · have v : d i = m ∧ g = Grp.one := Classical.byContradiction (fun z => a ⟨u,z⟩)
        have t : d i = n ∧ z = Grp.one := Classical.byContradiction (fun z => b ⟨u,z⟩)
        exact ⟨rfl,v.2.trans t.2.symm,v.1.symm.trans t.1⟩
      · unfold Z at w
        rw [ite_eq_right u,ite_eq_right u] at w
        have mn := bij.1 w
        subst n
        simp only [X,ite_eq_right u] at f
        exact ⟨rfl,cancelR f,rfl⟩
  · intro i g m
    unfold L
    split
    · exact .inl ⟨_,_,rfl⟩
    · exact .inr ⟨_,_,rfl⟩
  · intro i g m k z n e
    unfold R at e
    split at e <;> split at e
    · rename_i a b
      obtain ⟨u,v,rfl⟩ := mid.inj e
      obtain ⟨ik,gz⟩ := inj i g k z m a b u v
      exact ⟨ik,gz,rfl⟩
    · cases e
    · cases e
    · obtain ⟨u,v,_⟩ := top.inj e
      have eq := codeInjective (show code (i,m) = code (k,n) by omega)
      exact ⟨congrArg Prod.fst eq,tagInj v,congrArg Prod.snd eq⟩
  · intro i g m
    unfold R
    split
    · exact .inr ⟨_,_,rfl⟩
    · exact .inl ⟨_,_,_,rfl⟩
  · intro j y m
    obtain ⟨i,g,t,x,u⟩ := sur m j y
    exact ⟨i,g,m,by rw [show R i g m = mid (J i g m) (Y i g m) m from ite_eq_left t,x,u]⟩
  · intro i g m
    by_cases u : C i
    · have e : C i ∨ Grid.Rich P (π m) := .inl u
      unfold L R
      rw [ite_eq_left e]
      split
      · rename_i a
        obtain ⟨j,y⟩ := onC i g m u a.2
        obtain ⟨p,t,w⟩ := (fixRow c i).choose_spec (hit i u) (key i g m)
        unfold r
        rw [j,y,prod,ite_eq_left p,t,w,Grp.one_mul]
      · have p : P (l i g m) (J i g m) := (h.cols _).choose_spec
        unfold X Z
        simp only [ite_eq_left u]
        rw [prod,ite_eq_left p,Grp.assoc _ (q _ _),Grp.assoc,
          Grp.inv_mul,Grp.mul_one]
    · have a : ¬ (C i ∧ ¬ (d i = m ∧ g = Grp.one)) := fun t => u t.1
      unfold L R X Z
      simp only [ite_eq_right a,ite_eq_right u]
      by_cases b : Grid.Rich P (π m)
      · obtain ⟨p,e⟩ := onRich i g m u b
        have w : C i ∨ Grid.Rich P (π m) := .inr b
        unfold U
        rw [ite_eq_left w,ite_eq_left b,Grp.mul_one,prod,ite_eq_left p,e,Grp.assoc,
          Grp.mul_inv,Grp.mul_one]
      · let s : T := (2*code (i,m),tag g,0)
        let t : T := (2*code (i,m),0,0)
        obtain ⟨p,f⟩ := fixed m b s
        have v : A.v s (π m) = V i m :=
          sameMultiplier c _ (t := t) (s := s) rfl p (((fixed m b t).2).trans f.symm)
        have w : ¬ (C i ∨ Grid.Rich P (π m)) := fun a => a.elim u b
        unfold U
        unfold s at v p f
        rw [ite_eq_right w,ite_eq_right b,prod,ite_eq_left p,f,v,Grp.assoc,Grp.inv_mul,Grp.mul_one]

end Bi

