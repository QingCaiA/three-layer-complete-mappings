import Spare
namespace Two
open Bi Lift Lift.S Layers Cell
open scoped Classical
variable {G B : Type} {X Y D H I J : Nat → Prop} {a b p q r s k u v n : Nat}
variable [Grp G] [Numbered G] {A : Act G} {P : Nat → Nat → Prop} {Q : Nat → Nat → G}

variable {l j m : Nat}

structure Shape (P : Nat → Nat → Prop) (D H : Nat → Prop) (l j m n : Nat) : Prop where
  one : Edge P D H l j
  other : Edge P D H m n
  cover : ∀ t w, P t w → H t ∨ D w ∨ (t=l ∧ w=j) ∨ (t=m ∧ w=n)

theorem Shape.patch (d : Shape P D H l j m n)
    (sd : Sz D a) (sh : Sz H b) (da : 0<a) (hb : 0<b)
    (left : ∀ i t, H i → P i t) (right : ∀ i t, D t → P i t) : Patch P D H a b := by
  refine ⟨⟨sd,sh,da,hb,left,right,?_⟩,l+j+m+n,?_⟩
  · obtain ⟨x,g⟩ := sd.bound
    obtain ⟨y,k⟩ := sh.bound
    intro e
    obtain ⟨u,v,r,s,h⟩ := e (x+y+l+m)
    rcases d.cover _ _ h with f|f|f|f
    · have := k _ f; omega
    · have := g _ f; omega
    · omega
    omega
  intro t w e r s
  rcases ((d.cover _ _ e).resolve_left r).resolve_left s with f|f <;> omega

theorem Shape.turn (d : Shape P D H l j m n) :
    Shape (Compact.Transpose.flip P) H D j l n m := by
  refine ⟨⟨d.one.1,d.one.2.2,d.one.2.1⟩,⟨d.other.1,d.other.2.2,d.other.2.1⟩,?_⟩
  intro t w h
  rcases d.cover _ _ h with e|e|e|e
  · exact .inr (.inl e)
  · exact .inl e
  · exact .inr (.inr (.inl e.symm))
  exact .inr (.inr (.inr e.symm))

theorem Shape.swap (d : Shape P D H l j m n) : Shape P D H m n l j :=
  ⟨d.other,d.one,fun _ _ h => (d.cover _ _ h).imp_right (Or.imp_right Or.symm)⟩

def X0 (A : Act G) (D : Nat → Prop) := fun i => D i ∨ U A D i
def Y0 (A : Act G) (H : Nat → Prop) := fun i => H i ∨ V A H i

omit [Grp G] [Numbered G] in
theorem outsideX (i) (u : ¬ X0 A D i) : Hit A i :=
  Classical.byContradiction fun h => u (.inr ⟨fun d => u (.inl d),h⟩)

omit [Grp G] [Numbered G] in
theorem outsideY (m) (u : ¬ Y0 A H m) : EndHit A m :=
  Classical.byContradiction fun h => u (.inr ⟨fun d => u (.inl d),h⟩)

omit [Grp G] [Numbered G] in
theorem uniforms (h : Window.Common A) : UniformL A ∧ UniformR A := by
  constructor
  · intro t s j; obtain ⟨p,q,_⟩ := h t s; rw [p,q]; simp
  intro t s j; obtain ⟨_,_,_,p,q,_⟩ := h t s; rw [p,q]; simp

omit [Numbered G] in
theorem rightFixed (c : Law P Q A) (h : Window.Common A)
    (i) (v : EndHit A i) (t) : A.ran t i ∧ A.b t i=i := by
  obtain ⟨w,_,f,e,_⟩ := fixedRight c (endIff.mp v) 0
  have g := (uniforms h).2 w t i
  exact ⟨g.1.mp f,((g.2 f).symm.trans e)⟩

omit [Numbered G] in
theorem leftFixed (c : Law P Q A) (h : Window.Common A)
    (i) (v : Hit A i) (t) : A.dom t i ∧ A.a t i=i :=
  (Single.atTop (uniforms h).1 t i i).mp (selfReach c v)

omit [Numbered G] in
theorem paired (d : Shape P D H l j m n) (c : Law P Q A) (h : Window.Common A)
    (f : Seal A D H) (u : l≠m) (v : j≠n) : Y0 A H l ↔ X0 A D j := by
  obtain ⟨p,a,b⟩ := d.one
  let t : T := (0,0,0)
  constructor
  · intro y
    apply Classical.byContradiction
    intro no
    obtain ⟨r,e⟩ := leftFixed c h j (outsideX _ no) t
    obtain ⟨s,w⟩ := (c.link t l j).mp ⟨r,by rw [e]; exact p⟩
    have m := ((d.cover _ _ w).resolve_left (fun z => a (f.row _ _ s z))).resolve_left b
    exact (y.resolve_left a).2 ⟨t,l,s,(m.resolve_right fun z => v z.2).1⟩
  intro x
  apply Classical.byContradiction
  intro no
  obtain ⟨r,e⟩ := rightFixed c h l (outsideY _ no) t
  obtain ⟨s,w⟩ := (c.link t l j).mpr ⟨r,by rw [e]; exact p⟩
  have m := ((d.cover _ _ w).resolve_left a).resolve_left (fun z => b (f.col _ _ s z))
  exact (x.resolve_left b).2 ⟨t,j,s,(m.resolve_right fun z => u z.1).2⟩

noncomputable def weight (Y : Nat → Prop) (a p l : Nat) := if Y l then p else a
noncomputable def sum (Y : Nat → Prop) (a p l m : Nat) :=
  if l=m then weight Y a p l else weight Y a p l + weight Y a p m

theorem extend (sy : Sz Y q) (sh : Sz H b)
    (v : ¬H l) (w : ¬H m) (a p : Nat) :
    ∃ s t, Sz (plus (plus H l) m) s ∧ Sz (plus (plus Y l) m) t ∧
      p*s+t*a+q*p=p*b+q*a+sum Y a p l m+t*p := by
  by_cases h : l=m
  · subst m
    have z : Sz (plus (plus H l) l) (b+1) :=
      (sh.extra l v).rel (by intro i; simp [plus])
    by_cases y : Y l
    · exact ⟨_,_,z,sy.rel (X' := plus (plus Y l) l) (by intro i; unfold plus; grind),
        by simp [sum,weight,y,Nat.mul_succ]; omega⟩
    exact ⟨_,_,z,(sy.extra l y).rel (X' := plus (plus Y l) l) (by intro i; simp [plus]),
      by simp [sum,weight,y,Nat.mul_succ,Nat.succ_mul]; omega⟩
  have z := (sh.extra l v).extra m (by rintro (g|g); exact w g; exact h g.symm)
  by_cases y : Y l
  · by_cases i : Y m
    · exact ⟨_,_,z,sy.rel (X' := plus (plus Y l) m) (by intro i; unfold plus; grind),
        by simp [sum,weight,h,y,i,Nat.mul_succ]; omega⟩
    exact ⟨_,_,z,(sy.extra m i).rel (X' := plus (plus Y l) m) (by intro i; unfold plus; grind),
      by simp [sum,weight,h,y,i,Nat.mul_succ,Nat.succ_mul]; omega⟩
  by_cases i : Y m
  · exact ⟨_,_,z,(sy.extra l y).rel (X' := plus (plus Y l) m) (by intro i; unfold plus; grind),
      by simp [sum,weight,h,y,i,Nat.mul_succ,Nat.succ_mul]; omega⟩
  exact ⟨_,_,z,(sy.extra l y).extra m (by rintro (g|g); exact i g; exact h g.symm),
    by simp [sum,weight,h,y,i,Nat.mul_succ,Nat.succ_mul]; omega⟩

variable [Numbered B] {o : B}

theorem boundL (d : Shape P D H l j m n) (c : Law P Q A) (_h : Window.Common A)
    (f : Seal A D H) (sd : Sz D a) (sh : Sz H b)
    (sx : Sz (X0 A D) p) (sy : Sz (Y0 A H) q) (cm : HasCM (Floor.mul o P Q A)) :
    p*q-(p*b+q*a) ≤ sum (Y0 A H) a p l m := by
  have cover (t w) (e : P t w) : plus (plus H l) m t ∨ D w := by
    rcases d.cover _ _ e with a|a|a|a
    · exact .inl (.inl (.inl a))
    · exact .inr a
    · exact .inl (.inl (.inr a.1))
    exact .inl (.inr a.1)
  have col (t w) (g : A.dom t w) (v : X0 A D (A.a t w)) : D w :=
    f.col _ _ g (v.resolve_right fun x => x.2 ⟨_,_,g,rfl⟩)
  have row (t i) (g : A.ran t i) (u : plus (plus (Y0 A H) l) m (A.b t i)) :
      plus (plus H l) m i := by
    have step (x j) (e : Edge P D H x j) (a : A.b t i=x) : plus (plus H l) m i := by
      obtain ⟨w,r⟩ := (c.link t i j).mpr ⟨g,by rw [a]; exact e.1⟩
      exact (cover i _ r).resolve_right fun z => e.2.2 (f.col _ _ w z)
    rcases u with (v|v)|v
    · exact .inl (.inl (f.row _ _ g (v.resolve_right fun x => x.2 ⟨_,_,g,rfl⟩)))
    · exact step _ _ d.one v
    exact step _ _ d.other v
  obtain ⟨s,t,z,y,e⟩ := extend sy sh d.one.2.1 d.other.2.1 a p
  have bound := cut cm cover col row sd z sx y
  rw [Nat.mul_comm p t] at bound
  rw [Nat.mul_comm q p] at e
  omega

theorem boundR (d : Shape P D H l j m n) (c : Law P Q A) (_h : Window.Common A)
    (f : Seal A D H) (sd : Sz D a) (sh : Sz H b)
    (sx : Sz (X0 A D) p) (sy : Sz (Y0 A H) q) (cm : HasCM (Floor.mul o P Q A)) :
    p*q-(p*b+q*a) ≤ sum (X0 A D) b q j n := by
  have cover (t w) (e : P t w) : H t ∨ plus (plus D j) n w := by
    rcases d.cover _ _ e with a|a|a|a
    · exact .inl a
    · exact .inr (.inl (.inl a))
    · exact .inr (.inl (.inr a.2))
    exact .inr (.inr a.2)
  have row (t i) (g : A.ran t i) (v : Y0 A H (A.b t i)) : H i :=
    f.row _ _ g (v.resolve_right fun x => x.2 ⟨_,_,g,rfl⟩)
  have col (t i) (g : A.dom t i) (u : plus (plus (X0 A D) j) n (A.a t i)) :
      plus (plus D j) n i := by
    have step (y x) (e : Edge P D H y x) (a : A.a t i=x) : plus (plus D j) n i := by
      obtain ⟨w,r⟩ := (c.link t y i).mp ⟨g,by rw [a]; exact e.1⟩
      exact (cover _ i r).resolve_left fun z => e.2.1 (f.row _ _ w z)
    rcases u with (v|v)|v
    · exact .inl (.inl (f.col _ _ g (v.resolve_right fun x => x.2 ⟨_,_,g,rfl⟩)))
    · exact step _ _ d.one v
    exact step _ _ d.other v
  obtain ⟨s,t,z,y,e⟩ := extend sx sd d.one.2.2 d.other.2.2 b q
  have bound := cut cm cover col row z sh y sy
  omega

theorem crossBound (d : Shape P D H l j m n) (c : Law P Q A) (_h : Window.Common A)
    (f : Seal A D H) (sd : Sz D a) (sh : Sz H b)
    (sx : Sz (X0 A D) p) (sy : Sz (Y0 A H) q) (cm : HasCM (Floor.mul o P Q A))
    (live : ¬ Y0 A H m) (hot : ¬ X0 A D n) (e : l≠m) :
    p*q-(p*b+q*a) ≤ p+b+1 := by
  have cover (t w) (z : P t w) : plus H l t ∨ plus D n w := by
    rcases d.cover _ _ z with a|a|a|a
    · exact .inl (.inl a)
    · exact .inr (.inl a)
    · exact .inl (.inr a.1)
    exact .inr (.inr a.2)
  have row (t i) (g : A.ran t i) (v : Y0 A H (A.b t i)) : plus H l i :=
    .inl (f.row _ _ g (v.resolve_right fun x => x.2 ⟨_,_,g,rfl⟩))
  have col (t i) (g : A.dom t i) (u : plus (X0 A D) n (A.a t i)) : plus D n i := by
    rcases u with a|a
    · exact .inl (f.col _ _ g (a.resolve_right fun x => x.2 ⟨_,_,g,rfl⟩))
    obtain ⟨w,r⟩ := (c.link t m i).mp ⟨g,by rw [a]; exact d.other.1⟩
    rw [(rightFixed c _h _ (outsideY _ live) t).2] at r
    exact (cover _ _ r).resolve_left fun z => e (z.resolve_left d.other.2.1).symm
  have w := cut cm cover col row (sd.extra n d.other.2.2) (sh.extra l d.one.2.1) (sx.extra n hot) sy
  simp only [Nat.succ_mul,Nat.mul_succ] at w
  omega
end Two
