import Diagonal
namespace Cell
open Lift Bi Layers
open scoped Classical
abbrev Item (G : Type) := (Nat × Nat) × G
abbrev Slot (G : Type) := Bool × Item G
variable {G : Type} {D H X Y I J : Nat → Prop} {a b p q k x y n : Nat}
def Area (X Y : Nat → Prop) (t : Item G) := X t.1.1 ∧ Y t.1.2
def Slots (D H X Y : Nat → Prop) (s : Slot G) :=
  (s.1 = false ∧ Area X H s.2) ∨ (s.1 = true ∧ Area Y D s.2)
def Pay (D H : Nat → Prop) (t : Item G) (s : Slot G) :=
  (s.1 = false ∧ t.1.1 = s.2.1.1 ∧ H s.2.1.2) ∨
  (s.1 = true ∧ t.1.2 = s.2.1.1 ∧ D s.2.1.2)
def OneSlot (D H : Nat → Prop) (W : Item G → Prop) :=
  ∃ f : Item G → Slot G, (∀ t, W t → Pay D H t (f t)) ∧ MonoOn W f

variable [Numbered G]

theorem areaSize (G : Type) [Numbered G] (sx : Sz X p) (sy : Sz Y q) :
    Sz (Area X Y (G := G)) (p*q*Numbered.size G) :=
  ((sx.rect sy).rect (labels G)).rel fun _ => and_iff_left trivial

theorem slotSize (G : Type) [Numbered G] (sd : Sz D a) (sh : Sz H b)
    (sx : Sz X p) (sy : Sz Y q) :
    Sz (Slots D H X Y (G := G)) ((p*b+q*a)*Numbered.size G) := by
  have one (t : Bool) {W : Item G → Prop} {n} (s : Sz W n) :
      Sz (fun v : Slot G => v.1=t ∧ W v.2) n := by
    refine (s.map (f := fun v => (t,v)) (fun _ _ _ _ e => (Prod.mk.inj e).2)).rel ?_
    rintro ⟨u,z⟩; simp [img,eq_comm,and_comm]
  rw [Nat.add_mul]
  exact (one false (areaSize G sx sh)).join (one true (areaSize G sy sd))
    (fun _ u v => Bool.false_ne_true (u.1.symm.trans v.1))

def index (t : Item G) := code (code t.1,tag t.2)
theorem index_inj : Function.Injective (index (G := G)) := by
  intro s t h
  obtain ⟨e,f⟩ := Prod.mk.inj (codeInjective h)
  exact Prod.ext (codeInjective e) (tagInj f)
def number (w : Slot G) := code (w.1.toNat,index w.2)
theorem number_inj : Function.Injective (number (G := G)) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  obtain ⟨e,f⟩ := Prod.mk.inj (codeInjective h)
  exact Prod.ext (by cases i <;> cases j <;> first | rfl | contradiction) (index_inj f)

def DropSet (X Y : Nat → Prop) (Z : Item G → Prop) (t : Item G) := Area X Y t ∧ ¬ Z t
def Thin (Z : Item G → Prop) :=
  (∃ f : Item G → G, MonoOn Z (fun t => (t.1.1,f t))) ∧
  (∃ f : Item G → G, MonoOn Z (fun t => (t.1.2,f t)))

/-- Losing an axis saves at least one unit while the smaller rectangle is deficient. -/
theorem rectCost (xp : x ≤ p) (yq : y ≤ q) (need : x*b+y*a < x*y)
    (ok : p*q ≤ p*b+q*a+k) : x*y+(p-x)+(q-y) ≤ x*b+y*a+k := by
  have xa : a < x := Nat.lt_of_not_ge fun z => by
    have h := Nat.mul_le_mul_left y z
    rw [Nat.mul_comm y x] at h; omega
  have yb : b < y := Nat.lt_of_not_ge fun z => by
    have h := Nat.mul_le_mul_left x z; omega
  have h := Nat.mul_le_mul_left (p-x) yb
  have g := Nat.mul_le_mul_left (q-y) (Nat.lt_of_lt_of_le xa xp)
  rw [Nat.mul_succ,Nat.sub_mul,Nat.sub_mul] at h g
  have p1 := Nat.mul_le_mul_right b xp
  have p2 := Nat.mul_le_mul_right y xp
  have q1 := Nat.mul_le_mul_right p yq
  have q2 := Nat.mul_le_mul_right a yq
  rw [Nat.mul_comm q p,Nat.mul_comm y p] at g q1
  omega

variable {Z W : Item G → Prop}

theorem budget (sx : Sz X p) (sy : Sz Y q) (si : Sz I x) (sj : Sz J y)
    (ix : ∀ i, I i → X i) (jy : ∀ m, J m → Y m)
    (sw : Sz W n) (wi : ∀ t, W t → Area I J t ∧ ¬ Z t)
    (sz : Sz Z (k*Numbered.size G)) (zw : ∀ t, Z t → Area X Y t)
    (thin : Thin Z) (ok : p*q ≤ p*b+q*a+k) : n ≤ (x*b+y*a)*Numbered.size G := by
  have small := areaSize G si sj
  by_cases h : x*y ≤ x*b+y*a
  · exact Nat.le_trans (sw.sub small (fun t u => (wi t u).1)) (Nat.mul_le_mul_right _ h)
  have cost := rectCost (si.sub sx ix) (sj.sub sy jy) (Nat.lt_of_not_ge h) ok
  have M := Nat.mul_le_mul_right (Numbered.size G) cost
  simp only [Nat.add_mul] at M
  obtain ⟨⟨l,hl⟩,r,hr⟩ := thin
  obtain ⟨i,j,u,v,e⟩ := sz.part (fun t => I t.1.1)
  obtain ⟨m,z,f,g,w⟩ := u.part (fun t => J t.1.2)
  have left := v.compare ((sx.rest si ix).rect (labels G)) (f := fun t => (t.1.1,l t))
    ⟨fun t a => ⟨⟨(zw t a.1).1,a.2⟩,trivial⟩,fun t k a b => hl t k a.1 b.1⟩
  have right := g.compare ((sy.rest sj jy).rect (labels G)) (f := fun t => (t.1.2,r t))
    ⟨fun t a => ⟨⟨(zw t a.1.1).2,a.2⟩,trivial⟩,fun t k a b => hr t k a.1.1 b.1.1⟩
  have both := (sw.join f (fun t a b => (wi t a).2 b.1.1)).sub small
    (fun t q => q.elim (fun d => (wi t d).1) (fun d => ⟨d.1.2,d.2⟩))
  rw [Nat.add_mul]
  omega

def Rectangles (F : Item G → Prop) (a b : Nat) :=
  ∀ I J U x y r, Sz I x → Sz J y → Sz U r → (∀ t, U t → F t ∧ Area I J t) →
    r ≤ (x*b+y*a)*Numbered.size G

theorem hallSlots [Grp G] (sx : Sz X p) (sy : Sz Y q) (sd : Sz D a) (sh : Sz H b)
    {F : Item G → Prop} (inside : ∀ t, F t → Area X Y t) (ok : Rectangles F a b) :
    OneSlot D H F := by
  letI : Inhabited G := ⟨Grp.one⟩
  let A := img F index
  let R := fun i j => ∃ t w, F t ∧ index t=i ∧ Pay D H t w ∧ number w=j
  obtain ⟨n,s⟩ := (areaSize G sx sy).someSub (X' := F) inside
  have sa : Sz A n := s.map (fun _ _ _ _ e => index_inj e)
  have hall (T : Nat → Prop) (sub : ∀ i, T i → A i) : Count.FitsIn T (Neigh R T) := by
    let U := fun t => F t ∧ T (index t)
    let I := img U (fun t => t.1.1)
    let J := img U (fun t => t.1.2)
    have ix : ∀ i, I i → X i := by rintro _ ⟨t,h,rfl⟩; exact (inside _ h.1).1
    have jy : ∀ i, J i → Y i := by rintro _ ⟨t,h,rfl⟩; exact (inside _ h.1).2
    obtain ⟨x,si⟩ := sx.someSub ix
    obtain ⟨y,sj⟩ := sy.someSub jy
    obtain ⟨r,su⟩ := s.someSub (X' := U) fun _ t => t.1
    have st : Sz T r := (su.map (f := index) (fun _ _ _ _ e => index_inj e)).rel (by
      intro i
      constructor
      · rintro ⟨t,h,rfl⟩; exact h.2
      intro a
      obtain ⟨t,h,rfl⟩ := sub _ a
      exact ⟨t,⟨h,a⟩,rfl⟩)
    have le := ok I J U x y r si sj su (fun t h => ⟨h.1,⟨t,h,rfl⟩,t,h,rfl⟩)
    obtain ⟨f,u,g⟩ := st.embed (slotSize G sd sh si sj) le
    refine ⟨fun i => number (f i),fun i h => ?_,fun i j a b e => g i j a b (number_inj e)⟩
    rcases u i h with ⟨e,⟨t,l,m⟩,v⟩|⟨e,⟨t,l,m⟩,v⟩
    · exact ⟨_,l.2,t,f i,l.1,rfl,.inl ⟨e,m,v⟩,rfl⟩
    exact ⟨_,l.2,t,f i,l.1,rfl,.inr ⟨e,m,v⟩,rfl⟩
  obtain ⟨f,u,g⟩ := marriage sa.bound hall
  have offer (t) (h : F t) : ∃ w, Pay D H t w ∧ number w=f (index t) := by
    obtain ⟨t',w,_,e,p,j⟩ := u _ ⟨t,h,rfl⟩
    exact ⟨w,(index_inj e) ▸ p,j⟩
  let b := fun t => if h : F t then (offer t h).choose else default
  have use (t) (h : F t) : Pay D H t (b t) ∧ number (b t)=f (index t) := by
    simp only [b,dite_eq_left h]
    exact (offer t h).choose_spec
  refine ⟨b,fun t h => (use t h).1,fun t v i j e => index_inj (g _ _ ⟨t,i,rfl⟩ ⟨v,j,rfl⟩ ?_)⟩
  rw [← (use t i).2,← (use v j).2,e]

theorem centerHall [Grp G] (sx : Sz X p) (sy : Sz Y q) (sd : Sz D a) (sh : Sz H b)
    (sz : Sz Z (k*Numbered.size G)) (zw : ∀ t, Z t → Area X Y t)
    (thin : Thin Z) (ok : p*q ≤ p*b+q*a+k) :
    OneSlot D H (DropSet X Y Z) := by
  apply hallSlots sx sy sd sh (fun t h => h.1)
  intro I J W x y n si sj sw uw
  obtain ⟨x',ci⟩ := sx.someSub (X' := fun i => I i ∧ X i) fun _ h => h.2
  obtain ⟨y',cj⟩ := sy.someSub (X' := fun i => J i ∧ Y i) fun _ h => h.2
  have cost := budget sx sy ci cj (fun _ h => h.2) (fun _ h => h.2) sw
    (fun t h => ⟨⟨⟨(uw t h).2.1,(uw t h).1.1.1⟩,⟨(uw t h).2.2,(uw t h).1.1.2⟩⟩,(uw t h).1.2⟩)
    sz zw thin ok
  exact Nat.le_trans cost (Nat.mul_le_mul_right _ (Nat.add_le_add
    (Nat.mul_le_mul_right _ (ci.sub si (fun _ h => h.1)))
    (Nat.mul_le_mul_right _ (cj.sub sj (fun _ h => h.1)))))
end Cell
