import Window

namespace Bi.Window
open Layers Lift Lift.S
open scoped Classical

variable {G : Type} [Grp G] {P : Nat → Nat → Prop} {q : Nat → Nat → G}
    {A : Act G} {n : Nat}

/-- At most one of the two middle operands can have a high free index.
The same fresh index can therefore be reserved for either replacement. -/
private def Slot (P : Nat → Nat → Prop) (n : Nat) (U V : S G) (s : Nat) : Prop :=
  n < s ∧ ∀ a x l j y b, U = mid a x l → V = mid j y b → P l j →
    (n < l → P s j) ∧ (n < j → P l s)

private theorem slots (tail : Tail P A n) (U V : S G) :
    Unbd (fun z => z) (Slot P n U V) := by
  intro b
  have aux (l j) : ∃ s, max b n < s ∧
      (P l j → (n < l → P s j) ∧ (n < j → P l s)) := by
    by_cases p : P l j
    case neg => exact ⟨max b n + 1,Nat.lt_succ_self _,fun e => (p e).elim⟩
    by_cases u : n < l
    · obtain ⟨w,h⟩ := tail.near l j u p
      obtain ⟨s,t,e⟩ := h (max b n)
      exact ⟨s,t,fun _ => ⟨fun _ => e,fun z => (Nat.not_lt_of_ge w z).elim⟩⟩
    by_cases v : n < j
    · obtain ⟨s,t,e⟩ := (tail.far l j v p).2 (max b n)
      exact ⟨s,t,fun _ => ⟨fun z => (u z).elim,fun _ => e⟩⟩
    exact ⟨max b n + 1,Nat.lt_succ_self _,fun _ => ⟨fun z => (u z).elim,fun z => (v z).elim⟩⟩
  by_cases h : ∃ a x l j y m, U = mid a x l ∧ V = mid j y m
  · obtain ⟨a,x,l,j,y,m,rfl,rfl⟩ := h
    obtain ⟨s,e,v⟩ := aux l j
    refine ⟨s,Nat.lt_of_le_of_lt (Nat.le_max_left _ _) e,
      Nat.lt_of_le_of_lt (Nat.le_max_right _ _) e,?_⟩
    intro _ _ _ _ _ _ e f
    cases e
    cases f
    exact v
  exact ⟨max b n + 1,by change b < max b n + 1; omega,by omega,
    fun a x l j y m e f => (h ⟨a,x,l,j,y,m,e,f⟩).elim⟩

variable [Numbered G]

private def CellL (n s i : Nat) (g : G) (m : Nat) (U L : S G) :=
  L = Ltop i g m ∨ ∃ x l, L = mid i x l ∧ (l ≤ n → L = U) ∧ (n < l → l = s)

private def CellR (n s i : Nat) (g : G) (m : Nat) (V R : S G) :=
  R = Rtop i g m ∨ ∃ j y, R = mid j y m ∧ (j ≤ n → R = V) ∧ (n < j → j = s)

private theorem changeCell (u : Common A) (tail : Tail P A n)
    {i m s : Nat} {g : G} {U V : S G} (b : box n i m)
    (eq : prod P q A U V = mid i g m) (slot : Slot P n U V s) :
    ∃ z : S G × S G, CellL n s i g m U z.1 ∧ CellR n s i g m V z.2 ∧
      prod P q A z.1 z.2 = mid i g m := by
  rcases U with ⟨t,a,r⟩|⟨k,x,l⟩|⟨t,a,r⟩ <;>
    rcases V with ⟨v,d,w⟩|⟨j,y,h⟩|⟨v,d,w⟩ <;> try cases eq
  · by_cases e : A.dom (t,a,r) j
    case neg => simp [prod,e,base] at eq
    have f := eq
    rw [prod,ite_eq_left e] at f
    obtain ⟨ei,_,rfl⟩ := mid.inj f
    have small : j ≤ n := by
      apply Nat.le_of_not_lt
      intro high
      have jEq := (tail.left (t,a,r) j high).2.1.symm.trans ei
      exact Nat.not_lt_of_ge (jEq.symm ▸ b.1) high
    refine ⟨(Ltop i g h,mid j y h),.inl rfl,
      .inr ⟨j,y,rfl,fun _ => rfl,fun z => (Nat.not_lt_of_ge small z).elim⟩,?_⟩
    obtain ⟨p,v,w,_⟩ := u (0,key i g h,0) (t,a,r)
    simp only [Ltop,prod,p,v,w] at eq ⊢
    exact eq
  · by_cases e : A.ran (v,d,w) l
    case neg => simp [prod,e,base] at eq
    have f := eq
    rw [prod,ite_eq_left e] at f
    obtain ⟨rfl,_,em⟩ := mid.inj f
    have small : l ≤ n := by
      apply Nat.le_of_not_lt
      intro high
      have lEq := (tail.right (v,d,w) l high).2.1.symm.trans em
      exact Nat.not_lt_of_ge (lEq.symm ▸ b.2) high
    refine ⟨(mid k x l,Rtop k g m),
      .inr ⟨x,l,rfl,fun _ => rfl,fun z => (Nat.not_lt_of_ge small z).elim⟩,.inl rfl,?_⟩
    obtain ⟨_,_,_,p,t,a⟩ := u (2*key k g m,0,0) (v,d,w)
    simp only [Rtop,prod,p,t,a] at eq ⊢
    exact eq
  · by_cases p : P l j
    case neg => simp [prod,p,base] at eq
    have f := eq
    rw [prod,ite_eq_left p] at f
    obtain ⟨rfl,_,rfl⟩ := mid.inj f
    have aux := slot.2 k x l j y h rfl rfl p
    by_cases high : n < l
    · have small := (tail.near l j high p).1
      let x' := g * Grp.inv (q s j * y)
      refine ⟨(mid k x' s,mid j y h),
        .inr ⟨x',s,rfl,fun z => (Nat.not_lt_of_ge z slot.1).elim,fun _ => rfl⟩,
        .inr ⟨j,y,rfl,fun _ => rfl,fun z => (Nat.not_lt_of_ge small z).elim⟩,?_⟩
      change prod P q A (mid k x' s) (mid j y h) = _
      unfold x'
      rw [prod,ite_eq_left (aux.1 high),Grp.assoc _ (q _ _),Grp.assoc,Grp.inv_mul,Grp.mul_one]
    by_cases far : n < j
    · let y' := Grp.inv (x * q l s) * g
      refine ⟨(mid k x l,mid s y' h),
        .inr ⟨x,l,rfl,fun _ => rfl,fun z => (high z).elim⟩,
        .inr ⟨s,y',rfl,fun z => (Nat.not_lt_of_ge z slot.1).elim,fun _ => rfl⟩,?_⟩
      change prod P q A (mid k x l) (mid s y' h) = _
      unfold y'
      rw [prod,ite_eq_left (aux.2 far),← Grp.assoc,Grp.mul_inv,Grp.one_mul]
    exact ⟨(mid k x l,mid j y h),
      .inr ⟨x,l,rfl,fun _ => rfl,fun z => (high z).elim⟩,
      .inr ⟨j,y,rfl,fun _ => rfl,fun z => (far z).elim⟩,eq⟩



theorem normalize (u : Common A) (tail : Tail P A n)
    (cm : HasCM (prod P q A)) : Certificate P q A n := by
  obtain ⟨f,hf,hout⟩ := cm
  let U : Requests G := fun i g m => (hout.2 (mid i g m)).choose
  let V : Requests G := fun i g m => f (U i g m)
  have eq (i g m) : prod P q A (U i g m) (V i g m) = mid i g m := (hout.2 _).choose_spec
  have ui : Unique U := by
    intro i g m j y k e
    have a := eq i g m
    unfold V at a
    rw [e] at a
    exact mid.inj (a.symm.trans (eq j y k))
  have vi : Unique V := fun _ _ _ _ _ _ e => ui (hf.1 e)
  let enc := fun p : Nat × G × Nat => key p.1 p.2.1 p.2.2
  have ki : Function.Injective enc := by
    rintro ⟨i,g,m⟩ ⟨j,y,k⟩ e
    obtain ⟨rfl,rfl,rfl⟩ := keyInj e
    rfl
  obtain ⟨s,si,ss⟩ := allocate enc ki
    (fun p => Slot P n (U p.1 p.2.1 p.2.2) (V p.1 p.2.1 p.2.2))
    (fun _ => slots tail _ _)
  have idx {i g m j y k} (e : s (i,g,m) = s (j,y,k)) : i = j ∧ g = y ∧ m = k := by
    exact keyInj (congrArg enc (si e))
  have pick (i g m) : ∃ z : S G × S G, box n i m →
      CellL n (s (i,g,m)) i g m (U i g m) z.1 ∧
      CellR n (s (i,g,m)) i g m (V i g m) z.2 ∧
      prod P q A z.1 z.2 = mid i g m := by
    by_cases b : box n i m
    · obtain ⟨z,v⟩ := changeCell u tail b (eq i g m) (ss (i,g,m))
      exact ⟨z,fun _ => v⟩
    exact ⟨(base,base),fun h => (b h).elim⟩
  let L := fun i g m => (pick i g m).choose.1
  let R := fun i g m => (pick i g m).choose.2
  have ls (i g m) (b : box n i m) : CellL n (s (i,g,m)) i g m (U i g m) (L i g m) :=
    ((pick i g m).choose_spec b).1
  have rs (i g m) (b : box n i m) : CellR n (s (i,g,m)) i g m (V i g m) (R i g m) :=
    ((pick i g m).choose_spec b).2.1
  refine ⟨L,R,⟨?_,?_,?_,?_,fun i g m b => ((pick i g m).choose_spec b).2.2⟩,?_,?_⟩
  · intro i g m j y k b c e
    rcases ls i g m b with a|⟨x,l,a,lo,hi⟩ <;>
      rcases ls j y k c with d|⟨z,t,d,low,high⟩ <;>
      have v := a.symm.trans (e.trans d)
    · exact keyInj (top.inj v).2.1
    · cases v
    · cases v
    · have w := (mid.inj v).2.2
      subst t
      by_cases h : n < l
      · exact idx ((hi h).symm.trans (high h))
      have small := Nat.le_of_not_lt h
      exact ui ((lo small).symm.trans (e.trans (low small)))
  · intro i g m j y k b c e
    rcases rs i g m b with a|⟨l,x,a,lo,hi⟩ <;>
      rcases rs j y k c with d|⟨t,z,d,low,high⟩ <;>
      have v := a.symm.trans (e.trans d)
    · have z : 2 * key i g m = 2 * key j y k := (top.inj v).1
      exact keyInj (show key i g m = key j y k by omega)
    · cases v
    · cases v
    · have w := (mid.inj v).1
      subst t
      by_cases h : n < l
      · exact idx ((hi h).symm.trans (high h))
      have small := Nat.le_of_not_lt h
      exact vi ((lo small).symm.trans (e.trans (low small)))
  · intro i g m b
    rcases ls i g m b with a|⟨x,l,a,_⟩
    · exact .inl a
    · exact .inr ⟨x,l,a⟩
  · intro i g m b
    rcases rs i g m b with a|⟨j,y,a,_⟩
    · exact .inl a
    · exact .inr ⟨j,y,a⟩
  · intro l large i x j y
    have high (a z b r g m) (c : box n r m) (e : L r g m = mid a z b) (v : b = l) :
        s (r,g,m) = l := by
      rcases ls r g m c with h|⟨_,t,h,_,k⟩
      · cases h.symm.trans e
      have tEq := (mid.inj (h.symm.trans e)).2.2.trans v
      subst t
      exact (k large).symm
    rintro ⟨a,g,m,b,e⟩ ⟨w,z,t,c,d⟩
    obtain ⟨rfl,rfl,rfl⟩ := idx ((high _ _ _ _ _ _ b e rfl).trans (high _ _ _ _ _ _ c d rfl).symm)
    have eq' := mid.inj (e.symm.trans d)
    exact ⟨eq'.1,eq'.2.1⟩
  · intro j large y m z k
    have high (a g b r x t) (c : box n r t) (e : R r x t = mid a g b) (v : a = j) :
        s (r,x,t) = j := by
      rcases rs r x t c with h|⟨w,_,h,_,u⟩
      · cases h.symm.trans e
      have wEq := (mid.inj (h.symm.trans e)).1.trans v
      subst w
      exact (u large).symm
    rintro ⟨a,g,t,b,e⟩ ⟨w,v,l,c,d⟩
    obtain ⟨rfl,rfl,rfl⟩ := idx ((high _ _ _ _ _ _ b e rfl).trans (high _ _ _ _ _ _ c d rfl).symm)
    exact (mid.inj (e.symm.trans d)).2

end Bi.Window
