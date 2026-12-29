import Transactions
namespace Cell
open Bi Lift Lift.S Layers
open scoped Classical
variable {G B : Type} [Grp G] [Numbered G] {A : Act G} {P : Nat → Nat → Prop} {Q : Nat → Nat → G}
    {I J D H : Nat → Prop} {a b n : Nat} {flag : Bool}
    {F : Item G → Slot G} {Z W : Item G → Prop} {M R : Item G → S G}

def capTop (t : Item G) : S G := top (index t) 0 0

def Claim (P : Nat → Nat → Prop) (Q : Nat → Nat → G) (A : Act G) (I J H : Nat → Prop)
    (n : Nat) (flag : Bool) (Z : Item G → Prop) (M : Item G → S G)
    (W : Item G → Prop) (F : Item G → Slot G) (t : Item G) (x : S G) :=
  x=capTop t ∨ Bank n flag H W F t x ∨
    (Loose I J H flag x ∧ ((Z t ∧ M t=x) ∨ (¬ img Z M x ∧ Free P Q A flag t x)))

omit [Grp G] in
theorem cannotBank {t x} (bi : ∀ i, I i → i≤n) (bj : ∀ j, J j → j≤n)
    (p : Bank n flag H W F t x) (h : Loose I J H flag x) : False := by
  obtain ⟨v,rfl,e⟩ := p
  obtain ⟨u,r,a,z⟩ := h
  have eq := middle_inj z
  subst u
  rcases e with e|e
  · have l := bi _ r.1
    have g := bj _ r.2
    unfold cost at e; split at e <;> omega
  exact a e.2.1

theorem claimUnique (bi : ∀ i, I i → i≤n) (bj : ∀ j, J j → j≤n)
    (f : MonoOn W F) (m : MonoOn Z M) {t s x}
    (p : Claim P Q A I J H n flag Z M W F t x) (q : Claim P Q A I J H n flag Z M W F s x) :
    t=s := by
  have bank {t u x} (l : Bank n flag H W F t x) (r : Bank n flag H W F u x) : t=u :=
    use_unique (Z := fun _ => False) (M := id) (u := fun i => (index i,0,0))
      f (fun _ _ z => z.elim) (fun {_ _} e => index_inj (Prod.mk.inj e).1) l.allow r.allow
  rcases p with rfl|p|⟨h,z⟩
  · rcases q with e|⟨v,e,_⟩|⟨⟨v,_,_,e⟩,_⟩
    · exact index_inj (top.inj e).1
    · cases e
    cases e
  · rcases q with rfl|q|q
    · obtain ⟨_,e,_⟩ := p; cases e
    · exact bank p q
    exact (cannotBank bi bj p q.1).elim
  rcases q with rfl|q|⟨_,r⟩
  · obtain ⟨_,_,_,e⟩ := h; cases e
  · exact (cannotBank bi bj q h).elim
  rcases z with ⟨v,e⟩|⟨v,e⟩ <;> rcases r with ⟨w,d⟩|⟨w,d⟩
  · exact m _ _ v w (e.trans d.symm)
  · exact (w ⟨_,v,e⟩).elim
  · exact (v ⟨_,w,d⟩).elim
  exact middle_inj (e.symm.trans d)

theorem redeemDeals (br : Border P D H a b) (cl : Closed P A D H I J)
    (u : Window.Common A) (bi : Bdd I) (bj : Bdd J)
    (cert : Certificate P Q A I J D H a b) : RawBox P Q A I J := by
  obtain ⟨Z,L,R,z,c⟩ := cert
  let W := Hard P Q A I J D H Z L R
  obtain ⟨_,si⟩ := sizeNat bi
  obtain ⟨_,sj⟩ := sizeNat bj
  obtain ⟨F,w,f⟩ := hallSlots si sj br.sd br.sh (F := W) (fun t a => a.1) c
  obtain ⟨i,h⟩ := bi
  obtain ⟨j,k⟩ := bj
  let n := i+j
  have bx (t) (v : I t) : t ≤ n := Nat.le_trans (h _ v) (Nat.le_add_right _ _)
  have by' (t) (v : J t) : t ≤ n := Nat.le_trans (k _ v) (Nat.le_add_left _ _)
  let rel := fun t x y => Claim P Q A I J H n false Z L W F t x ∧
    Claim P Q A I J D n true Z R W F t y ∧ prod P Q A x y=middle t
  have serve (t) (v : Area I J t) : ∃ x y, rel t x y := by
    by_cases p : Z t
    · obtain ⟨_,l,r,d⟩ := z.real _ p
      exact ⟨_,_,.inr (.inr ⟨l,.inl ⟨p,rfl⟩⟩),.inr (.inr ⟨r,.inl ⟨p,rfl⟩⟩),d⟩
    by_cases l : Solo P Q A I J H false Z L t
    · obtain ⟨x,a,h,d⟩ := l
      obtain ⟨v,_,_,e⟩ := a
      exact ⟨x,capTop t,.inr (.inr ⟨⟨v,by assumption,by assumption,e⟩,.inr ⟨h,d⟩⟩),.inl rfl,
        (topSame u (index t,0,0) x ⟨v,e⟩).2.trans d⟩
    by_cases r : Solo P Q A I J D true Z R t
    · obtain ⟨y,a,h,d⟩ := r
      obtain ⟨v,_,_,e⟩ := a
      exact ⟨capTop t,y,.inl rfl,.inr (.inr ⟨⟨v,by assumption,by assumption,e⟩,.inr ⟨h,d⟩⟩),
        (topSame u (index t,0,0) y ⟨v,e⟩).1.trans d⟩
    have a : W t := ⟨v,p,l,r⟩
    obtain ⟨x,y,b,d,e⟩ := realPay (A := A) (Q := Q) br t
      (fun _ q => bx _ (cl.di _ q)) (fun _ q => by' _ (cl.hj _ q)) a (w t a)
    exact ⟨x,y,.inr (.inl b),.inr (.inl d),e⟩
  let g := fun t => if v : Area I J t then ((serve t v).choose,(serve t v).choose_spec.choose)
    else (base,base)
  have ok (t) (v : Area I J t) : rel t (g t).1 (g t).2 := by
    simp only [g,dite_eq_left v]; exact (serve t v).choose_spec.choose_spec
  refine ⟨fun i x m => (g ((i,m),x)).1,fun i x m => (g ((i,m),x)).2,?_,?_,
    fun i x m a b => (ok ((i,m),x) ⟨a,b⟩).2.2⟩
  · intro i x m j y r a b e
    have w := (ok ((i,m),x) a).1
    change (g ((i,m),x)).1 = (g ((j,r),y)).1 at e
    rw [e] at w
    cases claimUnique bx by' f z.lhs w (ok ((j,r),y) b).1
    exact ⟨rfl,rfl,rfl⟩
  intro i x m j y r a b e
  have w := (ok ((i,m),x) a).2.1
  change (g ((i,m),x)).2 = (g ((j,r),y)).2 at e
  rw [e] at w
  cases claimUnique bx by' f z.rhs w (ok ((j,r),y) b).2.1
  exact ⟨rfl,rfl,rfl⟩

theorem patchIff [Numbered B] (o : B) (d : Patch P D H a b) (c : Law P Q A)
    (ux : Bdd (U A D)) (vy : Bdd (V A H)) (u : Window.Common A) :
    HasCM (Floor.mul o P Q A) ↔
    Certificate P Q A (First P A D H) (Last P A D H) D H a b := by
  have l : UniformL A := by
    intro t s j; obtain ⟨p,q,_⟩ := u t s; rw [p,q]; simp
  have r : UniformR A := by
    intro t s j; obtain ⟨_,_,_,p,q,_⟩ := u t s; rw [p,q]; simp
  obtain ⟨f,h,_⟩ := footprint d c ux vy l r
  rw [Floor.bridge,windowIff d.support c d.nw f]
  exact ⟨readDeals h u d.sd d.sh,redeemDeals d.toBorder h u f.cs.1 f.bj⟩
end Cell
