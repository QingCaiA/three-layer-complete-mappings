import Team
namespace Two
open Bi Lift Lift.S Layers Cell
open scoped Classical
variable {G B : Type} {X Y D H I J : Nat → Prop} {a b p q r s k u v n : Nat}
variable [Grp G] [Numbered G] {A : Act G} {P : Nat → Nat → Prop} {Q : Nat → Nat → G}

def AtMost (C : Nat → Prop) (a : Nat) := ∃ f, Into C (fun i => i<a) f

structure Map2 where
  total : Nat
  split : Nat
  i : Nat → Nat
  m : Nat → Bool → Nat
  l : Nat → Nat
  j : Nat → Nat

def Occ (f : Nat → Nat) (n y : Nat) := fun t => t < n ∧ f t = y

def Saved (d : Map2) (k j : Nat) :=
  k<d.total ∧ d.i k=j ∧
    ∀ c e, ∃ t, t<d.total ∧ d.j t=j ∧ d.m t e=d.m k c

structure Plan (P : Nat → Nat → Prop) (X Y D H : Nat → Prop) (a b p q k : Nat)
    (d : Map2) : Prop where
  len : k ≤ d.total
  src : ∀ t, t<d.total → P (d.l t) (d.j t) ∧ ¬ H (d.l t) ∧ ¬ D (d.j t)
  rows : ∀ t, t<k → X (d.i t)
  ext : ∀ t, t<d.total → X (d.i t) ∨ ∃ l, ¬ H l ∧ P l (d.i t)
  cols : ∀ t c, t<d.total → Y (d.m t c)
  sep : ∀ t w c e, t<d.total → w<d.total → d.i t=d.i w → d.m t c=d.m w e → t=w ∧ c=e
  lin : ∀ t w, t<d.total → w<d.total → d.i t=d.i w → d.l t=d.l w → t=w
  rin : ∀ t w c, t<d.total → w<d.total → d.m t c=d.m w c → d.j t=d.j w → t=w
  row : ∀ t w, t<k → w<k → d.i t=d.i w → (k≤p ∨ (t<d.split ↔ w<d.split)) → t=w
  col : ∀ t w c, t<k → w<k → d.m t c=d.m w c → (k≤q ∨ (t<d.split ↔ w<d.split)) → t=w
  lmax : ∀ l, ¬ Y l → AtMost (Occ d.l d.total l) a
  rmax : ∀ j, ¬ X j → AtMost (Occ d.j d.total j) b ∨
    (AtMost (Occ d.j d.total j) (b+1) ∧ Saved d k j)

def domain (n : Nat) (t : Job G) := t.1 < n ∧ True

omit [Grp G] in
theorem domSz (G : Type) [Numbered G] (n : Nat) : Sz (domain (G := G) n) (n*Numbered.size G) :=
  (Sz.range n).rect (labels G)

omit [Grp G] in
theorem limits {f z : Job G → Item G} {cost : Item G → Nat} {h : Nat → Nat}
    (i : MonoOn (domain n) f) (e : ∀ t, cost (f t)=h t.1)
    (m : ∀ j, ¬ Y j → AtMost (Occ h n j) a ∨
      (AtMost (Occ h n j) (a+1) ∧ ∃ V, Sz V (Numbered.size G) ∧
        ∀ t, V t → img (domain n) f t ∧ img (domain n) z t ∧ cost t=j)) :
    Limit (fun t => img (domain n) f t ∧ ¬ img (domain n) z t) cost Y a := by
  intro j y
  let F := fun t => img (domain n) f t ∧ cost t=j
  let W := fun t => (img (domain n) f t ∧ ¬ img (domain n) z t) ∧ cost t=j
  obtain ⟨s,u⟩ := ((domSz G n).map i).someSub (X' := W) (fun _ v => v.1.1)
  have count {v b} (sv : Sz v b) (w : ∀ t, v t → F t) {a} (l : AtMost (Occ h n j) a) :
      b ≤ a*Numbered.size G := by
    obtain ⟨g,r⟩ := l
    let T := fun t : Job G => Occ h n j t.1 ∧ True
    obtain ⟨c,sc⟩ := (domSz G n).someSub (X' := T) fun _ y => ⟨y.1.1,trivial⟩
    apply Nat.le_trans _ (sc.compare (domSz G a) (f := fun t => (g t.1,t.2))
      ⟨fun _ h => ⟨r.1 _ h.1,trivial⟩,fun _ _ x y e =>
        Prod.ext (r.2 _ _ x.1 y.1 (Prod.mk.inj e).1) (Prod.mk.inj e).2⟩)
    apply sv.sub (sc.map (f := f) (fun _ _ x y => i _ _ ⟨x.1.1,trivial⟩ ⟨y.1.1,trivial⟩))
    intro t y
    obtain ⟨⟨m,l,rfl⟩,a⟩ := w _ y
    exact ⟨m,⟨⟨l.1,(e m).symm.trans a⟩,trivial⟩,rfl⟩
  refine ⟨s,u,?_⟩
  have sub (t) (w : W t) : F t := ⟨w.1.1,w.2⟩
  rcases m j y with l|⟨l,V,sv,subv⟩
  · exact count u sub l
  have d := count (u.join sv (fun t h p => h.1.2 (subv t p).2.1))
    (fun t b => b.elim (sub t) (fun h => ⟨(subv t h).1,(subv t h).2.2⟩)) l
  rw [Nat.succ_mul] at d; omega

omit [Grp G] in
theorem surj {f : G → G} (h : Function.Injective f) : Function.Surjective f := by
  intro x
  apply Classical.byContradiction
  intro no
  have s := (labels G).map (f := f) (fun _ _ _ _ e => h e)
  have t := (s.extra x (by rintro ⟨j,_,v⟩; exact no ⟨j,v⟩)).sub (labels G) (fun _ _ => trivial)
  omega

omit [Grp G] [Numbered G] in
theorem thin {z : Job G → Item G} {m : Item G → Nat} {d : Nat} {e : Prop}
    (i : MonoOn (domain k) z)
    (h : ∀ t w, t<k → w<k → ∀ x, m (z (t,x)) = m (z (w,x)) →
      (e ∨ (t<d ↔ w<d)) → t=w) : Lines (img (domain k) z) m e := by
  let off := fun t (v : img (domain k) z t) => v.choose
  let T := img (domain k) z
  have back (t) (u : domain k t) (v : T (z t)) : off _ v=t :=
    i _ _ v.choose_spec.1 u v.choose_spec.2
  by_cases a : ∃ x, T x
  · let g := fun t => if v : T t then off t v else off _ a.choose_spec
    have b (t) (u : domain k t) : g (z t)=t := by
      have v : T (z t) := ⟨t,u,rfl⟩
      simp only [g,dite_eq_left v,back t u]
    refine ⟨fun t => (g t).2,fun t => (g t).1<d,?_⟩
    rintro _ _ ⟨⟨t,x⟩,u,rfl⟩ ⟨⟨w,y⟩,v,rfl⟩ eq l r
    simp only [b _ u,b _ v] at l r
    subst y
    exact congrArg z (Prod.ext (h t w u.1 v.1 x eq r) rfl)
  have empty (t) (u : T t) : False := a ⟨t,u⟩
  exact ⟨fun t => t.2,fun _ => True,fun _ _ h => (empty _ h).elim⟩

theorem deploy [Numbered B] (o : B) (h : Patch P D H a b) (c : Law P Q A)
    (com : Window.Common A) (sx : Sz X p) (sy : Sz Y q)
    (dx : ∀ i, D i → X i) (hy : ∀ m, H m → Y m)
    (ix : ∀ i, ¬ X i → Hit A i) (my : ∀ m, ¬ Y m → EndHit A m)
    (fx : ∀ i, X i → First P A D H i) (fy : ∀ i, Y i → Last P A D H i)
    (eq : k=p*q-(p*b+q*a)) {d : Map2} (v : Plan P X Y D H a b p q k d) :
    HasCM (Floor.mul o P Q A) := by
  obtain ⟨f,g,fi,weak⟩ := weakDiagonal G
  let z := fun t : Job G => ((d.i t.1,d.m t.1 (g t.2)),t.2*f t.2)
  let l := fun t : Job G => ((d.i t.1,d.l t.1),t.2 * Grp.inv (Q (d.l t.1) (d.j t.1)))
  let r := fun t : Job G => ((d.j t.1,d.m t.1 (g t.2)),f t.2)
  have inj : MonoOn (domain d.total) z := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h k e
    obtain ⟨⟨w,u⟩,a⟩ := (Prod.mk.inj e).imp_left Prod.mk.inj
    obtain ⟨m,n⟩ := v.sep _ _ _ _ h.1 k.1 w u
    exact Prod.ext m (weak (Prod.ext a n))
  have li : MonoOn (domain d.total) l := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h k e
    obtain ⟨⟨w,u⟩,a⟩ := (Prod.mk.inj e).imp_left Prod.mk.inj
    have m : i=j := v.lin _ _ h.1 k.1 w u
    subst j
    exact Prod.ext rfl (rc a)
  have ri : MonoOn (domain d.total) r := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h k e
    obtain ⟨⟨w,u⟩,a⟩ := (Prod.mk.inj e).imp_left Prod.mk.inj
    have m : x=y := fi a
    subst y
    exact Prod.ext (v.rin _ _ _ h.1 k.1 u w) rfl
  apply clearTeam o h c com sx sy dx hy ix my (domain d.total) z l r inj li ri
  · intro t u
    obtain ⟨a,b,e⟩ := v.src _ u.1
    have row : First P A D H (d.i t.1) :=
      (v.ext _ u.1).elim (fx _) (fun g => .inr (.inr g))
    have col := fy _ (v.cols _ (g t.2) u.1)
    refine ⟨⟨row,col⟩,⟨l t,⟨row,.inr (.inr ⟨_,e,a⟩)⟩,b,rfl⟩,
      ⟨r t,⟨.inr (.inr ⟨_,b,a⟩),col⟩,e,rfl⟩,?_⟩
    simp only [l,r,z,middle,prod,ite_eq_left a,Grp.assoc,Grp.inv_mul,Grp.one_mul]
  · have sub (t : Job G) (u : domain k t) : domain d.total t := ⟨Nat.lt_of_lt_of_le u.1 v.len,trivial⟩
    have small : MonoOn (domain k) z := fun _ _ r t => inj _ _ (sub _ r) (sub _ t)
    apply singleSubset (doubleHall sx sy h.sd h.sh h.da h.hb eq ((domSz G k).map small)
      ?_ (thin (d := d.split) small ?_) (thin (d := d.split) small ?_))
    · intro t a
      refine ⟨a.1,?_⟩
      rintro ⟨w,b,e⟩
      exact a.2 ⟨w,sub _ b,e⟩
    · rintro _ ⟨t,u,rfl⟩
      exact ⟨v.rows _ u.1,v.cols _ _ (sub _ u).1⟩
    · exact fun t w l r _ => v.row t w l r
    exact fun t w l r x => v.col t w (g x) l r
  · exact limits (h := d.l) li (fun _ => rfl) (fun l w => .inl (v.lmax l w))
  apply limits (h := d.j) ri (fun _ => rfl)
  intro j x
  rcases v.rmax j x with b|⟨b,u,e,m⟩
  · exact .inl b
  let F := fun y => z (k,y)
  have sp := (labels G).map (f := F) (fun x y _ _ h =>
    (Prod.mk.inj (inj (k,x) (k,y) ⟨u,trivial⟩ ⟨u,trivial⟩ h)).2)
  refine .inr ⟨b,_,sp,?_⟩
  rintro _ ⟨t,_,rfl⟩
  obtain ⟨y,ey⟩ := surj fi (t * f t)
  obtain ⟨w,a,i,p⟩ := m (g t) (g y)
  refine ⟨⟨(w,y),⟨a,trivial⟩,?_⟩,⟨(k,t),⟨u,trivial⟩,rfl⟩,e⟩
  exact Prod.ext (Prod.ext (i.trans e.symm) p) ey
end Two
