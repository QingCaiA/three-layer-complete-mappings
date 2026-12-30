import Normalize

namespace Bi.Window
open Layers Lift Lift.S
open scoped Classical

variable {G : Type} [Grp G] [Numbered G] {P : Nat → Nat → Prop} {q : Nat → Nat → G}
    {A : Act G} {n : Nat}

/-- For each output, the top entries also name its private placeholders.
No middle operand uses a free index outside the finite interval. -/
def Menu (P : Nat → Nat → Prop) (q : Nat → Nat → G) (A : Act G) (n i : Nat) (g : G)
    (m : Nat) (L R : S G) : Prop :=
  (L = Ltop i g m ∧ ∃ j y, R = mid j y m ∧ j ≤ n ∧
    (prod P q A L R = mid i g m ∨ Grid.Deep P j)) ∨
  (R = Rtop i g m ∧ ∃ x l, L = mid i x l ∧ l ≤ n ∧
    (prod P q A L R = mid i g m ∨ Grid.Rich P l)) ∨
  (∃ x l j y, L = mid i x l ∧ R = mid j y m ∧ l ≤ n ∧ j ≤ n ∧
    prod P q A L R = mid i g m)

def Compact (P : Nat → Nat → Prop) (q : Nat → Nat → G) (A : Act G) (n : Nat) : Prop :=
  ∃ L R : Requests G, UniqueOn (box n) L ∧ UniqueOn (box n) R ∧
    ∀ i g m, box n i m → Menu P q A n i g m (L i g m) (R i g m)

private theorem shrink {U V : Requests G} (tail : Tail P A n)
    (w : Stage P q A (box n) U V) : Compact P q A n := by
  let L : Requests G := fun i g m =>
    if ∃ x l, U i g m = mid i x l ∧ l ≤ n then U i g m else Ltop i g m
  let R : Requests G := fun i g m =>
    if ∃ j y, V i g m = mid j y m ∧ j ≤ n then V i g m else Rtop i g m
  refine ⟨L,R,?_,?_,?_⟩
  · intro i g m j y k b c e
    unfold L at e
    split at e <;> split at e
    · exact w.li b c e
    · rename_i h _
      obtain ⟨x,l,v,_⟩ := h
      cases v.symm.trans e
    · rename_i _ h
      obtain ⟨x,l,v,_⟩ := h
      cases e.trans v
    · exact keyInj (top.inj e).2.1
  · intro i g m j y k b c e
    unfold R at e
    split at e <;> split at e
    · exact w.ri b c e
    · rename_i h _
      obtain ⟨a,x,v,_⟩ := h
      cases v.symm.trans e
    · rename_i _ h
      obtain ⟨a,x,v,_⟩ := h
      cases e.trans v
    · have t : 2 * key i g m = 2 * key j y k := (top.inj e).1
      exact keyInj (show key i g m = key j y k by omega)
  · intro i g m b
    have eq := w.eq i g m b
    rcases w.ls i g m b with a|⟨x,l,a⟩ <;>
      rcases w.rs i g m b with d|⟨j,y,d⟩ <;>
      rw [a,d] at eq <;> unfold L R <;> rw [a,d]
    · cases eq
    · have small : j ≤ n := by
        apply Nat.le_of_not_lt
        intro high
        obtain ⟨t,v,_⟩ := tail.left (0,key i g m,0) j high
        unfold Ltop at eq
        rw [prod,ite_eq_left t,v] at eq
        have e := (mid.inj eq).1
        exact Nat.not_lt_of_ge (e.symm ▸ b.1) high
      have f : ¬ (∃ x l, Ltop i g m = mid i x l ∧ l ≤ n) := by
        rintro ⟨_,_,e,_⟩
        cases e
      have t : ∃ j' y', mid j y m = mid j' y' m ∧ j' ≤ n := ⟨j,y,rfl,small⟩
      rw [ite_eq_right f,ite_eq_left t]
      exact .inl ⟨rfl,j,y,rfl,small,.inl eq⟩
    · have small : l ≤ n := by
        apply Nat.le_of_not_lt
        intro high
        obtain ⟨t,v,_⟩ := tail.right (2*key i g m,0,0) l high
        unfold Rtop at eq
        rw [prod,ite_eq_left t,v] at eq
        have e := (mid.inj eq).2.2
        exact Nat.not_lt_of_ge (e.symm ▸ b.2) high
      have f : ¬ (∃ j y, Rtop i g m = mid j y m ∧ j ≤ n) := by
        rintro ⟨_,_,e,_⟩
        cases e
      have t : ∃ x' l', mid i x l = mid i x' l' ∧ l' ≤ n := ⟨x,l,rfl,small⟩
      rw [ite_eq_left t,ite_eq_right f]
      exact .inr (.inl ⟨rfl,x,l,rfl,small,.inl eq⟩)
    · have p : P l j := by
        apply Classical.byContradiction
        intro bad
        simp [prod,bad,base] at eq
      have leL : (∃ x' l', mid i x l = mid i x' l' ∧ l' ≤ n) ↔ l ≤ n := by
        constructor
        · rintro ⟨_,_,e,v⟩
          exact (mid.inj e).2.2.symm ▸ v
        · exact fun v => ⟨x,l,rfl,v⟩
      have leR : (∃ j' y', mid j y m = mid j' y' m ∧ j' ≤ n) ↔ j ≤ n := by
        constructor
        · rintro ⟨_,_,e,v⟩
          exact (mid.inj e).1.symm ▸ v
        · exact fun v => ⟨j,y,rfl,v⟩
      simp only [leL,leR]
      by_cases t : l ≤ n
      · rw [ite_eq_left t]
        by_cases s : j ≤ n
        · rw [ite_eq_left s]
          exact .inr (.inr ⟨x,l,j,y,rfl,rfl,t,s,eq⟩)
        · rw [ite_eq_right s]
          exact .inr (.inl ⟨rfl,x,l,rfl,t,.inr (tail.far _ _ (Nat.lt_of_not_ge s) p).2⟩)
      · obtain ⟨s,h⟩ := tail.near _ _ (Nat.lt_of_not_ge t) p
        rw [ite_eq_right t,ite_eq_left s]
        exact .inl ⟨rfl,j,y,rfl,s,.inr h⟩




private def SourceL (n s i : Nat) (g : G) (m : Nat) (U L : S G) :=
  L = Ltop i g m ∨ ∃ x l, L = mid i x l ∧ (l ≤ n → L = U) ∧ (n < l → l = s)

private def SourceR (n s i : Nat) (g : G) (m : Nat) (V R : S G) :=
  R = Rtop i g m ∨ ∃ j y, R = mid j y m ∧ (j ≤ n → R = V) ∧ (n < j → j = s)


private theorem offer {i m : Nat} {g : G} {U V : S G}
    (menu : Menu P q A n i g m U V) :
    Unbd (fun z => z) (fun s => ∃ z : S G × S G, SourceL n s i g m U z.1 ∧
      SourceR n s i g m V z.2 ∧ prod P q A z.1 z.2 = mid i g m) := by
  intro b
  rcases menu with ⟨rfl,j,y,rfl,lo,e⟩ | ⟨rfl,x,l,rfl,lo,e⟩ | ⟨x,l,j,y,rfl,rfl,lo,low,e⟩
  · rcases e with eq|deep
    · exact ⟨b+1,Nat.lt_succ_self _,(Ltop i g m,mid j y m),.inl rfl,
        .inr ⟨j,y,rfl,fun _ => rfl,fun z => (Nat.not_lt_of_ge lo z).elim⟩,eq⟩
    obtain ⟨s,h,p⟩ := deep (max b n)
    have hi := Nat.lt_of_le_of_lt (Nat.le_max_right b n) h
    let x := g * Grp.inv (q s j * y)
    refine ⟨s,Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h,(mid i x s,mid j y m),
      .inr ⟨x,s,rfl,fun z => (Nat.not_lt_of_ge z hi).elim,fun _ => rfl⟩,
      .inr ⟨j,y,rfl,fun _ => rfl,fun z => (Nat.not_lt_of_ge lo z).elim⟩,?_⟩
    change prod P q A (mid i x s) (mid j y m) = _
    unfold x
    rw [prod,ite_eq_left p,Grp.assoc _ (q _ _),Grp.assoc,Grp.inv_mul,Grp.mul_one]
  · rcases e with eq|rich
    · exact ⟨b+1,Nat.lt_succ_self _,(mid i x l,Rtop i g m),
        .inr ⟨x,l,rfl,fun _ => rfl,fun z => (Nat.not_lt_of_ge lo z).elim⟩,.inl rfl,eq⟩
    obtain ⟨s,h,p⟩ := rich (max b n)
    have hi := Nat.lt_of_le_of_lt (Nat.le_max_right b n) h
    let y := Grp.inv (x * q l s) * g
    refine ⟨s,Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h,(mid i x l,mid s y m),
      .inr ⟨x,l,rfl,fun _ => rfl,fun z => (Nat.not_lt_of_ge lo z).elim⟩,
      .inr ⟨s,y,rfl,fun z => (Nat.not_lt_of_ge z hi).elim,fun _ => rfl⟩,?_⟩
    change prod P q A (mid i x l) (mid s y m) = _
    unfold y
    rw [prod,ite_eq_left p,← Grp.assoc,Grp.mul_inv,Grp.one_mul]
  · exact ⟨b+1,Nat.lt_succ_self _,(mid i x l,mid j y m),
      .inr ⟨x,l,rfl,fun _ => rfl,fun z => (Nat.not_lt_of_ge lo z).elim⟩,
      .inr ⟨j,y,rfl,fun _ => rfl,fun z => (Nat.not_lt_of_ge low z).elim⟩,e⟩

theorem expandMenu (p : Compact P q A n) : Certificate P q A n := by
  obtain ⟨U,V,ui,vi,menu⟩ := p
  let enc := fun p : Nat × G × Nat => key p.1 p.2.1 p.2.2
  have ki : Function.Injective enc := by
    rintro ⟨i,g,m⟩ ⟨j,y,k⟩ e
    obtain ⟨rfl,rfl,rfl⟩ := keyInj e
    rfl
  let request := fun (p : Nat × G × Nat) (s : Nat) =>
    ∃ z : S G × S G, box n p.1 p.2.2 →
      SourceL n s p.1 p.2.1 p.2.2 (U p.1 p.2.1 p.2.2) z.1 ∧
      SourceR n s p.1 p.2.1 p.2.2 (V p.1 p.2.1 p.2.2) z.2 ∧
      prod P q A z.1 z.2 = mid p.1 p.2.1 p.2.2
  have many (p) : Unbd (fun z => z) (request p) := by
    obtain ⟨i,g,m⟩ := p
    intro b
    by_cases z : box n i m
    · obtain ⟨s,e,p,h⟩ := offer (menu i g m z) b
      exact ⟨s,e,p,fun _ => h⟩
    exact ⟨b+1,Nat.lt_succ_self _,(base,base),fun k => (z k).elim⟩
  obtain ⟨s,si,ss⟩ := allocate enc ki request many
  have idx {i g m j y k} (e : s (i,g,m) = s (j,y,k)) : i = j ∧ g = y ∧ m = k := by
    exact keyInj (congrArg enc (si e))
  have pick (i g m) : ∃ z : S G × S G, box n i m →
      SourceL n (s (i,g,m)) i g m (U i g m) z.1 ∧
      SourceR n (s (i,g,m)) i g m (V i g m) z.2 ∧
      prod P q A z.1 z.2 = mid i g m := ss (i,g,m)
  let L := fun i g m => (pick i g m).choose.1
  let R := fun i g m => (pick i g m).choose.2
  have ls (i g m) (b : box n i m) : SourceL n (s (i,g,m)) i g m (U i g m) (L i g m) :=
    ((pick i g m).choose_spec b).1
  have rs (i g m) (b : box n i m) : SourceR n (s (i,g,m)) i g m (V i g m) (R i g m) :=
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
      exact ui b c ((lo small).symm.trans (e.trans (low small)))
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
      exact vi b c ((lo small).symm.trans (e.trans (low small)))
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


theorem compactIff (tail : Tail P A n) : Compact P q A n ↔ Certificate P q A n :=
  ⟨expandMenu,fun ⟨_,_,w,_⟩ => shrink tail w⟩

end Bi.Window
