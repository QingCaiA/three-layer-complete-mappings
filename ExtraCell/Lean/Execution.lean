import Repairs
namespace Cell
open Bi Lift Lift.S Layers
open scoped Classical
variable {G : Type} {I J H D X Y Z' : Nat → Prop}
  {Z W : Item G → Prop} {F : Item G → Slot G} {M : Item G → Item G}
  {n : Nat} {b : Bool} {u : Item G → T}

def middle (v : Item G) := mid v.1.1 v.2 v.1.2
def cost (b : Bool) (v : Item G) := if b then v.1.1 else v.1.2
def addr (b : Bool) (v : Item G) : Slot G :=
  (b,if b then (v.1.swap,v.2) else v)

theorem addr_inj (b : Bool) : Function.Injective (addr (G := G) b) := by
  rintro ⟨⟨a,c⟩,g⟩ ⟨⟨x,y⟩,h⟩ e
  cases b <;> simp [addr] at e ⊢ <;> grind

theorem middle_inj : Function.Injective (middle (G := G)) := by
  rintro ⟨⟨a,c⟩,g⟩ ⟨⟨x,y⟩,h⟩ e
  simp [middle] at e ⊢; grind

def Booked (b : Bool) (D : Nat → Prop) (W : Item G → Prop) (F : Item G → Slot G)
    (Z : Item G → Prop) (M : Item G → Item G) (t v : Item G) :=
  (D (cost b v) ∧ W t ∧ F t = addr b v) ∨
    (¬ D (cost b v) ∧ ((Z t ∧ M t=v) ∨ (t=v ∧ ¬ img Z M v)))

def Allowed [Numbered G] (n : Nat) (u : Item G → T) (b : Bool) (D : Nat → Prop)
    (W : Item G → Prop) (F : Item G → Slot G) (Z : Item G → Prop) (M : Item G → Item G)
    (t : Item G) (x : S G) :=
  x = useTop (u t) ∨ ∃ v, x = middle v ∧
      (cost b v = n+1+index t ∨ (cost b v ≤ n ∧ Booked b D W F Z M t v))

theorem booked_unique (f : MonoOn W F) (m : MonoOn Z M) {t s v}
    (x : Booked b D W F Z M t v) (y : Booked b D W F Z M s v) : t=s := by
  rcases x with ⟨c,a,e⟩|⟨c,⟨a,e⟩|⟨a,e⟩⟩
  · have p := y.resolve_right (fun h => h.1 c)
    exact f _ _ a p.2.1 (e.trans p.2.2.symm)
  · rcases (y.resolve_left (fun h => c h.1)).2 with h|h
    · exact m _ _ a h.1 (e.trans h.2.symm)
    exact (h.2 ⟨t,a,e⟩).elim
  rcases (y.resolve_left (fun h => c h.1)).2 with h|h
  · exact (e ⟨s,h.1,h.2⟩).elim
  exact a.trans h.1.symm

variable [Numbered G]

theorem use_unique (f : MonoOn W F) (m : MonoOn Z M) (i : Function.Injective u) {t s x}
    (r : Allowed n u b D W F Z M t x) (q : Allowed n u b D W F Z M s x) : t=s := by
  rcases r with rfl|⟨v,rfl,h⟩ <;> rcases q with e|⟨w,e,g⟩
  · exact i (useTopInj e)
  · cases e
  · cases e
  have eq := middle_inj e
  subst w
  rcases h with h|h <;> rcases g with g|g
  · exact index_inj (Nat.add_left_cancel (h.symm.trans g))
  · have := g.1; omega
  · have := h.1; omega
  exact booked_unique f m h.2 g.2

variable [Grp G] {P : Nat → Nat → Prop} {Q : Nat → Nat → G}
    {A : Act G} {a h l0 j0 k : Nat} {l r : Item G → G}

def Bank (n : Nat) (b : Bool) (D : Nat → Prop) (W : Item G → Prop)
    (F : Item G → Slot G) (t : Item G) (x : S G) :=
  ∃ v, x = middle v ∧ (cost b v = n+1+index t ∨
    (cost b v ≤ n ∧ D (cost b v) ∧ W t ∧ F t = addr b v))

omit [Grp G] in
theorem Bank.allow {t : Item G} {x} (h : Bank n b D W F t x) :
    Allowed n u b D W F Z M t x := by
  obtain ⟨v,e,z⟩ := h
  exact .inr ⟨v,e,z.imp_right fun h => ⟨h.1,.inl h.2⟩⟩

theorem realPay (s : Border P D H a h) (t : Item G)
    (d : ∀ i, D i → i ≤ n) (e : ∀ i, H i → i ≤ n) (w : W t) (f : Pay D H t (F t)) :
    ∃ x y, Bank n false H W F t x ∧ Bank n true D W F t y ∧
      prod P Q A x y = middle t := by
  let j := n+1+index t
  rcases t with ⟨⟨i,m⟩,g⟩
  generalize eq : F ((i,m),g) = z at f
  rcases z with ⟨b,⟨p,c⟩,z⟩
  simp only [Pay] at f
  rcases f with ⟨rfl,rfl,u'⟩|⟨rfl,rfl,v'⟩
  · let y := Grp.inv (z * Q c j) * g
    refine ⟨mid i z c,mid j y m,⟨((i,c),z),rfl,.inr ⟨e c u',⟨u',w,eq⟩⟩⟩,
      ⟨((j,m),y),rfl,.inl rfl⟩,?_⟩
    simp only [prod,ite_eq_left (s.left c j u'),middle,y,← Grp.assoc,Grp.mul_inv,Grp.one_mul]
  let x := g * Grp.inv (Q j c * z)
  refine ⟨mid i x j,mid c z m,⟨((i,j),x),rfl,.inl rfl⟩,
    ⟨((c,m),z),rfl,.inr ⟨d c v',⟨v',w,eq⟩⟩⟩,?_⟩
  simp only [prod,ite_eq_left (s.right j c v'),middle,x,Grp.assoc,Grp.inv_mul,Grp.mul_one]

theorem payPair (s : Border P D H a h) (t : Item G)
    (d : ∀ i, D i → i ≤ n) (e : ∀ i, H i → i ≤ n) (u v : Item G → T)
    (M N : Item G → Item G) (w : W t) (f : Pay D H t (F t)) :
    ∃ x y, Allowed n u false H W F Z M t x ∧ Allowed n v true D W F Z N t y ∧
      prod P Q A x y = middle t := by
  obtain ⟨x,y,p,q,z⟩ := realPay (Q := Q) (A := A) s t d e w f
  exact ⟨x,y,p.allow,q.allow,z⟩

theorem realizeBoard (s : Border P D H a h) (c : Law P Q A)
    (dx : ∀ i, D i → X i) (hy : ∀ m, H m → Y m)
    (ix : ∀ i, ¬ X i → Hit A i) (my : ∀ m, ¬ Y m → EndHit A m)
    (dj : ¬ D j0) (hl : ¬ H l0)
    (z : Pack X Y (Q l0 j0) k Z l r) (ex : ∀ t, Z t → P l0 j0)
    (bills : OneSlot D H (Bills X Y Z l0 j0 l r))
    (bi : Bdd I) (bj : Bdd J) : RawBox P Q A I J := by
  obtain ⟨x,bx⟩ := bi
  obtain ⟨y,by'⟩ := bj
  obtain ⟨d,bd⟩ := s.sd.bound
  obtain ⟨e,be⟩ := s.sh.bound
  let n := x+y+d+e+j0+l0
  have dn (i) (h : D i) : i ≤ n := by have := bd i h; unfold n; omega
  have hn (i) (h : H i) : i ≤ n := by have := be i h; unfold n; omega
  let W := Bills X Y Z l0 j0 l r
  let M := leftUse l0 l
  let N := rightUse j0 r
  have il : MonoOn Z M := fun _ _ p q eq =>
    z.left _ _ p q (congrArg (fun t : Item G => (t.1.1,t.2)) eq)
  have ir : MonoOn Z N := fun _ _ p q eq =>
    z.right _ _ p q (congrArg (fun t : Item G => (t.1.2,t.2)) eq)
  obtain ⟨f,pay,uni⟩ := bills
  let R := fun (t : Item G) (v : T) => ¬ X t.1.1 →
    A.dom v t.1.1 ∧ A.a v t.1.1 = t.1.1 ∧ A.u v t.1.1 = Grp.one
  let S' := fun (t : Item G) (v : T) => ¬ Y t.1.2 →
    A.ran v t.1.2 ∧ A.b v t.1.2 = t.1.2 ∧ A.v v t.1.2 = Grp.one
  have ar (t) : Unbd tn (R t) := by
    intro b
    by_cases h : X t.1.1
    · exact ⟨(0,b+1,0),codeBig _ _,fun z => (z h).elim⟩
    obtain ⟨w,k,p⟩ := fixedAbundant c (ix _ h) b
    exact ⟨w,k,fun _ => p⟩
  have as' (t) : Unbd tn (S' t) := by
    intro b
    by_cases h : Y t.1.2
    · exact ⟨(0,b+1,0),codeBig _ _,fun z => (z h).elim⟩
    obtain ⟨w,k,p⟩ := fixedRight c (endIff.mp (my _ h)) b
    exact ⟨w,k,fun _ => p⟩
  obtain ⟨u,iu,pu⟩ := allocate index index_inj R ar
  obtain ⟨v,iv,pv⟩ := allocate index index_inj S' as'
  let B := fun t x y => Allowed n u false H W f Z M t x ∧ Allowed n v true D W f Z N t y ∧
    prod P Q A x y = middle t
  have build (t) (a : Area I J t) : ∃ x y, B t x y := by
    by_cases b : W t
    · exact payPair s t dn hn u v M N b (pay _ b)
    by_cases j : ¬ X t.1.1
    · obtain ⟨d,w,g⟩ := pu t j
      refine ⟨useTop (u t),middle t,.inl rfl,.inr ⟨t,rfl,.inr ⟨?_,.inr ⟨fun h => j (dx _ h),
        .inr ⟨rfl,fun p => b (.inr (.inr ⟨j,p⟩))⟩⟩⟩⟩,?_⟩
      · change t.1.1 ≤ n; have := bx _ a.1; unfold n; omega
      simp only [useTop,middle,prod,ite_eq_left d,w,g,Grp.one_mul]
    by_cases i : ¬ Y t.1.2
    · obtain ⟨d,w,g⟩ := pv t i
      refine ⟨middle t,useTop (v t),.inr ⟨t,rfl,.inr ⟨?_,.inr ⟨fun h => i (hy _ h),
        .inr ⟨rfl,fun p => b (.inr (.inl ⟨i,p⟩))⟩⟩⟩⟩,.inl rfl,?_⟩
      · change t.1.2 ≤ n; have := by' _ a.2; unfold n; omega
      simp only [useTop,middle,prod,ite_eq_left d,w,g,Grp.mul_one]
    have m : Z t := Classical.byContradiction fun p =>
      b (.inl ⟨⟨Classical.not_not.mp j,Classical.not_not.mp i⟩,p⟩)
    refine ⟨middle (M t),middle (N t),
      .inr ⟨M t,rfl,.inr ⟨?_,.inr ⟨hl,.inl ⟨m,rfl⟩⟩⟩⟩,
      .inr ⟨N t,rfl,.inr ⟨?_,.inr ⟨dj,.inl ⟨m,rfl⟩⟩⟩⟩,?_⟩
    · change l0 ≤ n; unfold n; omega
    · change j0 ≤ n; unfold n; omega
    simp only [middle,M,N,leftUse,rightUse,prod,ite_eq_left (ex t m),z.mul t m]
  let fn := fun t => if h : Area I J t then ((build t h).choose,(build t h).choose_spec.choose)
    else (base,base)
  have ok (t) (a : Area I J t) : B t (fn t).1 (fn t).2 := by
    simp only [fn,dite_eq_left a]
    exact (build t a).choose_spec.choose_spec
  refine ⟨fun i g m => (fn ((i,m),g)).1,fun i g m => (fn ((i,m),g)).2,?_,?_,
    fun i g m a b => (ok ((i,m),g) ⟨a,b⟩).2.2⟩
  · intro i g m j y r a b e
    have w := (ok ((i,m),g) a).1
    change (fn ((i,m),g)).1 = (fn ((j,r),y)).1 at e
    rw [e] at w
    cases use_unique uni il iu w (ok ((j,r),y) b).1
    exact ⟨rfl,rfl,rfl⟩
  intro i g m j y r a b e
  have w := (ok ((i,m),g) a).2.1
  change (fn ((i,m),g)).2 = (fn ((j,r),y)).2 at e
  rw [e] at w
  cases use_unique uni ir iv w (ok ((j,r),y) b).2.1
  exact ⟨rfl,rfl,rfl⟩
end Cell
