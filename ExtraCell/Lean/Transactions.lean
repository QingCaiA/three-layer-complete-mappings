import Footprint
namespace Cell
open Bi Lift Lift.S Layers
open scoped Classical
variable {G : Type} [Grp G] {A : Act G} {P : Nat → Nat → Prop} {Q : Nat → Nat → G}
    {I J D H : Nat → Prop} {a b : Nat}

def Loose (I J B : Nat → Prop) (b : Bool) (x : S G) :=
  ∃ v, Area I J v ∧ ¬ B (cost b v) ∧ x = middle v
def Free (P : Nat → Nat → Prop) (Q : Nat → Nat → G) (A : Act G) (b : Bool)
    (t : Item G) (x : S G) :=
  (if b then prod P Q A (top 0 0 0) x else prod P Q A x (top 0 0 0)) = middle t

def Solo (P : Nat → Nat → Prop) (Q : Nat → Nat → G) (A : Act G) (I J B : Nat → Prop)
    (b : Bool) (Z : Item G → Prop) (L : Item G → S G) (t : Item G) :=
  ∃ x, Loose I J B b x ∧ ¬ img Z L x ∧ Free P Q A b t x

def Hard (P : Nat → Nat → Prop) (Q : Nat → Nat → G) (A : Act G) (I J D H : Nat → Prop)
    (Z : Item G → Prop) (L R : Item G → S G) (t : Item G) :=
  Area I J t ∧ ¬ Z t ∧ ¬ Solo P Q A I J H false Z L t ∧ ¬ Solo P Q A I J D true Z R t

structure Deals (P : Nat → Nat → Prop) (Q : Nat → Nat → G) (A : Act G) (I J D H : Nat → Prop)
    (Z : Item G → Prop) (L R : Item G → S G) : Prop where
  lhs : MonoOn Z L
  rhs : MonoOn Z R
  real : ∀ t, Z t → Area I J t ∧ Loose I J H false (L t) ∧ Loose I J D true (R t) ∧
    prod P Q A (L t) (R t) = middle t

def Certificate [Numbered G] (P : Nat → Nat → Prop) (Q : Nat → Nat → G) (A : Act G)
    (I J D H : Nat → Prop) (a b : Nat) :=
  ∃ Z L R, Deals P Q A I J D H Z L R ∧ Rectangles (Hard P Q A I J D H Z L R) a b

theorem topSame (u : Window.Common A) (t : T) (x : S G) (h : ∃ v, x=middle v) :
    prod P Q A (useTop t) x = prod P Q A (top 0 0 0) x ∧
    prod P Q A x (useTop t) = prod P Q A x (top 0 0 0) := by
  obtain ⟨⟨⟨i,j⟩,g⟩,rfl⟩ := h
  obtain ⟨p,q,r,s,w,z⟩ := u t (0,0,0)
  simp only [prod,useTop,middle,p,q,r,s,w,z,true_and]

theorem splitDeal (cl : Closed P A D H I J) (u : Window.Common A)
    {t : Item G} (m : Area I J t) {x y} (e : prod P Q A x y=middle t) :
    (∃ w, Pay D H t w ∧ (if w.1 then y else x) = marked w) ∨
    (Loose I J H false x ∧ Loose I J D true y) ∨
    (Loose I J H false x ∧ Free P Q A false t x) ∨
    (Loose I J D true y ∧ Free P Q A true t y) := by
  rcases t with ⟨⟨i,m'⟩,g⟩
  cases x <;> cases y <;> simp only [middle,prod,base] at e <;> first | cases e | skip
  · rename_i a b c j y n
    split at e <;> try contradiction
    rename_i d
    obtain ⟨rfl,rfl,rfl⟩ := mid.inj e
    by_cases h : D j
    · exact .inl ⟨(true,(n,j),y),.inr ⟨rfl,rfl,h⟩,rfl⟩
    refine .inr (.inr (.inr ⟨⟨((j,n),y),⟨cl.left _ _ d m.1,m.2⟩,h,rfl⟩,?_⟩))
    exact (topSame (P := P) (Q := Q) u (a,b,c) _ ⟨((j,n),y),rfl⟩).1.symm.trans
      (by simp only [middle,useTop,prod,ite_eq_left d])
  · rename_i i' x l a b c
    split at e <;> try contradiction
    rename_i d
    obtain ⟨rfl,rfl,rfl⟩ := mid.inj e
    by_cases h : H l
    · exact .inl ⟨(false,(i',l),x),.inl ⟨rfl,rfl,h⟩,rfl⟩
    refine .inr (.inr (.inl ⟨⟨((i',l),x),⟨m.1,cl.right _ _ d m.2⟩,h,rfl⟩,?_⟩))
    exact (topSame (P := P) (Q := Q) u (a,b,c) _ ⟨((i',l),x),rfl⟩).2.symm.trans
      (by simp only [middle,useTop,prod,ite_eq_left d])
  rename_i i' x l j y n
  split at e <;> try contradiction
  rename_i d
  obtain ⟨rfl,rfl,rfl⟩ := mid.inj e
  by_cases h : D j
  · exact .inl ⟨(true,(n,j),y),.inr ⟨rfl,rfl,h⟩,rfl⟩
  by_cases k : H l
  · exact .inl ⟨(false,(i',l),x),.inl ⟨rfl,rfl,k⟩,rfl⟩
  obtain ⟨a,b⟩ := cl.support _ _ d k h
  exact .inr (.inl ⟨⟨((i',l),x),⟨m.1,a⟩,k,rfl⟩,⟨((j,n),y),⟨b,m.2⟩,h,rfl⟩⟩)

variable [Numbered G]

theorem readDeals (cl : Closed P A D H I J) (u : Window.Common A)
    (sd : Sz D a) (sh : Sz H b) (raw : RawBox P Q A I J) :
    Certificate P Q A I J D H a b := by
  letI : Inhabited G := ⟨Grp.one⟩
  obtain ⟨l,r,p,q,h⟩ := raw
  let L := fun t : Item G => l t.1.1 t.2 t.1.2
  let R := fun t : Item G => r t.1.1 t.2 t.1.2
  let Z := fun t => Area I J t ∧ Loose I J H false (L t) ∧ Loose I J D true (R t)
  have eq (t) (m : Area I J t) : prod P Q A (L t) (R t)=middle t := h _ _ _ m.1 m.2
  have li : MonoOn (Area I J) L := by
    rintro ⟨⟨i,j⟩,g⟩ ⟨⟨k,n⟩,x⟩ a b e
    obtain ⟨rfl,rfl,rfl⟩ := p a b e; rfl
  have ri : MonoOn (Area I J) R := by
    rintro ⟨⟨i,j⟩,g⟩ ⟨⟨k,n⟩,x⟩ a b e
    obtain ⟨rfl,rfl,rfl⟩ := q a b e; rfl
  refine ⟨Z,L,R,⟨fun _ _ i j => li _ _ i.1 j.1,fun _ _ i j => ri _ _ i.1 j.1,
    fun t a => ⟨a.1,a.2.1,a.2.2,eq t a.1⟩⟩,?_⟩
  intro X Y U x y n sx sy su sub
  let E := fun t (w : Slot G) => (if w.1 then R t else L t)=marked w
  apply su.select (slotSize G sd sh sx sy) (R := E)
  · intro t a
    obtain ⟨⟨at',nz,noL,noR⟩,b⟩ := sub t a
    rcases splitDeal cl u at' (eq _ at') with ⟨w,c,d⟩|z|z|z
    · refine ⟨w,?_,d⟩
      rcases c with ⟨f,m,g⟩|⟨f,m,g⟩
      · exact .inl ⟨f,m ▸ b.1,g⟩
      exact .inr ⟨f,m ▸ b.2,g⟩
    · exact (nz ⟨at',z⟩).elim
    · refine (noL ⟨L t,z.1,?_,z.2⟩).elim
      rintro ⟨i,w,k⟩
      exact nz ((li _ _ w.1 at' k) ▸ w)
    refine (noR ⟨R t,z.1,?_,z.2⟩).elim
    rintro ⟨i,w,k⟩
    exact nz ((ri _ _ w.1 at' k) ▸ w)
  intro t s w i j e f
  unfold E at e f
  have z := e.trans f.symm
  split at z
  · exact ri _ _ (sub _ i).1.1 (sub _ j).1.1 z
  exact li _ _ (sub _ i).1.1 (sub _ j).1.1 z
end Cell
