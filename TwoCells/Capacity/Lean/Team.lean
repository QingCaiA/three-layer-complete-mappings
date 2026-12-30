import DoubleHall
namespace Two
open Bi Lift Lift.S Layers Cell
open scoped Classical
variable {G B : Type} {X Y D H I J : Nat → Prop} {a b p q r s k u v n : Nat}
variable [Grp G] [Numbered G] {A : Act G} {P : Nat → Nat → Prop} {Q : Nat → Nat → G}

variable {Z W L R : Item G → Prop}
def Limit (Z : Item G → Prop) (d : Item G → Nat) (Y : Nat → Prop) (a : Nat) :=
  ∀ j, ¬ Y j → ∃ m, Sz (fun t => Z t ∧ d t=j) m ∧ m ≤ a*Numbered.size G

theorem arrange {d : Item G → Nat} (h : Limit L d Y a) (sd : Sz D a) :
    ∃ f : Item G → Nat × G, (∀ t, L t → ¬ Y (d t) → D (f t).1) ∧
      MonoOn (fun t => ¬ Y (d t) ∧ L t) (fun t => (d t,f t)) := by
  letI : Inhabited G := ⟨Grp.one⟩
  have part (j) (v : ¬ Y j) : ∃ f, Into (fun t => L t ∧ d t=j)
      (fun z : Nat × G => D z.1 ∧ True) f := by
    obtain ⟨m,u,w⟩ := h j v
    exact u.embed (sd.rect (labels G)) w
  let g := fun j => if v : ¬ Y j then (part j v).choose else fun _ => default
  have good (j) (v : ¬ Y j) : Into (fun t => L t ∧ d t=j)
      (fun z : Nat × G => D z.1 ∧ True) (g j) := by
    simp only [g,dite_eq_left v]
    exact (part j v).choose_spec
  refine ⟨fun t => g (d t) t,fun t a b => ((good _ b).1 _ ⟨a,rfl⟩).1,?_⟩
  intro t u a b e
  obtain ⟨m,l⟩ := Prod.mk.inj e
  dsimp only at l
  rw [← m] at l
  exact (good _ a.1).2 _ _ ⟨a.2,rfl⟩ ⟨b.2,m.symm⟩ l

def Total (W L R : Item G → Prop) (X Y : Nat → Prop) (t : Item G) :=
  W t ∨ (¬ Y t.1.2 ∧ L t) ∨ (¬ X t.1.1 ∧ R t)

omit [Grp G] [Numbered G] in
theorem singleSubset (u : OneSlot D H W) (sub : ∀ t, Z t → W t) : OneSlot D H Z := by
  obtain ⟨f,p,q⟩ := u
  exact ⟨f,fun t h => p _ (sub _ h),fun _ _ h k => q _ _ (sub _ h) (sub _ k)⟩

theorem distribute (sd : Sz D a) (sh : Sz H b) (w : OneSlot D H W)
    (iw : ∀ t, W t → Area X Y t)
    (l : Limit L (fun t => t.1.2) Y a) (r : Limit R (fun t => t.1.1) X b) :
    OneSlot D H (Total W L R X Y) := by
  obtain ⟨f,p,i⟩ := arrange l sd
  obtain ⟨g,q,j⟩ := arrange r sh
  let U := fun t : Item G => ¬ Y t.1.2 ∧ L t
  let V := fun t : Item G => ¬ X t.1.1 ∧ R t
  let F := fun t : Item G => (true,(t.1.2,(f t).1),(f t).2)
  let T := fun t : Item G => (false,(t.1.1,(g t).1),(g t).2)
  let E := fun t => U t ∨ V t
  let N := fun t => @ite _ (U t) (Classical.propDecidable _) (F t) (T t)
  have m : MonoOn E N := by
    apply twoBills (U := U) (V := V) (f := F) (g := T)
    · intro t u a b e
      exact i _ _ a b (congrArg (fun z : Slot G => (z.2.1.1,z.2.1.2,z.2.2)) e)
    · intro t u a b e
      exact j _ _ a b (congrArg (fun z : Slot G => (z.2.1.1,z.2.1.2,z.2.2)) e)
    intro _ _ _ _ e; cases (Prod.mk.inj e).1
  obtain ⟨h,s,v⟩ := w
  apply sumBills v m _ s
  · intro t e
    unfold N; split
    · have u : U t := by assumption
      exact .inr ⟨rfl,rfl,p _ u.2 u.1⟩
    have u := e.resolve_left (by assumption)
    exact .inl ⟨rfl,rfl,q _ u.2 u.1⟩
  intro t j a b eq
  have z := s _ a
  rw [eq] at z
  unfold N at z
  split at z
  · have eq : t.1.2 = j.1.2 := ((z.resolve_left (fun z => by cases z.1)).2.1)
    exact (show U j by assumption).1 (eq ▸ (iw t a).2)
  have eq : t.1.1 = j.1.1 := ((z.resolve_right (fun z => by cases z.1)).2.1)
  exact (b.resolve_left (by assumption)).1 (eq ▸ (iw t a).1)

omit [Grp G] in
theorem rectanglesOf (sd : Sz D a) (sh : Sz H b) (u : OneSlot D H W) :
    Rectangles W a b := by
  obtain ⟨f,p,q⟩ := u
  intro I J U x y m si sj su a
  apply su.compare (slotSize G sd sh si sj) (f := f)
  refine ⟨?_,fun i j u v => q i j (a _ u).1 (a _ v).1⟩
  intro t h
  obtain ⟨w,i,j⟩ := a t h
  rcases p t w with ⟨l,e,r⟩|⟨l,e,r⟩
  · exact .inl ⟨l,e ▸ i,r⟩
  exact .inr ⟨l,e ▸ j,r⟩

abbrev Job (G : Type) := Nat × G

theorem clearTeam [Numbered B] (o : B) (d : Patch P D H a b) (c : Law P Q A)
    (com : Window.Common A) (sx : Sz X p) (sy : Sz Y q)
    (dx : ∀ i, D i → X i) (hy : ∀ m, H m → Y m)
    (ix : ∀ i, ¬ X i → Hit A i) (my : ∀ m, ¬ Y m → EndHit A m)
    (E : Job G → Prop) (z l r : Job G → Item G)
    (inj : MonoOn E z) (li : MonoOn E l) (ri : MonoOn E r)
    (deal : ∀ t, E t → Area (First P A D H) (Last P A D H) (z t) ∧
      Loose (First P A D H) (Last P A D H) H false (middle (l t)) ∧
      Loose (First P A D H) (Last P A D H) D true (middle (r t)) ∧
      prod P Q A (middle (l t)) (middle (r t)) = middle (z t))
    (board : OneSlot D H (DropSet X Y (img E z)))
    (left : Limit (fun t => img E l t ∧ ¬ img E z t) (fun t => t.1.2) Y a)
    (right : Limit (fun t => img E r t ∧ ¬ img E z t) (fun t => t.1.1) X b) :
    HasCM (Floor.mul o P Q A) := by
  letI : Inhabited G := ⟨Grp.one⟩
  let Z := img E z
  let inv := fun t => if h : Z t then h.choose else default
  have back (t) (h : E t) : inv (z t)=t := by
    have m : Z (z t) := ⟨t,h,rfl⟩
    simp only [inv,dite_eq_left m]
    exact inj _ _ m.choose_spec.1 h m.choose_spec.2
  let L := fun t => middle (l (inv t))
  let R := fun t => middle (r (inv t))
  have u : Bdd (U A D) := by
    obtain ⟨n,h⟩ := sx.bound
    exact ⟨n,fun i t => h _ (Classical.byContradiction fun w => t.2 (ix _ w))⟩
  have v : Bdd (V A H) := by
    obtain ⟨n,h⟩ := sy.bound
    exact ⟨n,fun i t => h _ (Classical.byContradiction fun w => t.2 (my _ w))⟩
  apply (patchIff o d c u v com).mpr
  refine ⟨Z,L,R,⟨?_,?_,?_⟩,rectanglesOf d.sd d.sh ?_⟩
  · rintro _ _ ⟨t,h,rfl⟩ ⟨w,k,rfl⟩ e
    simp only [L,back _ h,back _ k] at e
    exact congrArg z (li _ _ h k (middle_inj e))
  · rintro _ _ ⟨t,h,rfl⟩ ⟨w,k,rfl⟩ e
    simp only [R,back _ h,back _ k] at e
    exact congrArg z (ri _ _ h k (middle_inj e))
  · rintro _ ⟨t,h,rfl⟩
    simp only [L,R,back _ h]
    exact deal t h
  apply singleSubset (distribute d.sd d.sh board (fun _ h => h.1) left right)
  rintro t ⟨h,nz,nl,nr⟩
  by_cases g : X t.1.1
  · by_cases e : Y t.1.2
    · exact .inl ⟨⟨g,e⟩,nz⟩
    refine .inr (.inl ⟨e,?_,nz⟩)
    obtain ⟨w,_,hw,ew,gw⟩ := fixedRight c (endIff.mp (my _ e)) 0
    apply Classical.byContradiction
    intro no
    apply nl
    refine ⟨middle t,⟨t,h,fun y => e (hy _ y),rfl⟩,?_,?_⟩
    · rintro ⟨_,⟨x,m,rfl⟩,b⟩
      simp only [L,back x m] at b
      exact no ⟨x,m,middle_inj b⟩
    change prod P Q A (middle t) (top 0 0 0) = _
    rw [← (topSame (P := P) (Q := Q) com w _ ⟨t,rfl⟩).2]
    simp only [prod,middle,useTop,ite_eq_left hw,ew,gw,Grp.mul_one]
  refine .inr (.inr ⟨g,?_,nz⟩)
  obtain ⟨w,_,hw,ew,gw⟩ := fixedAbundant c (ix _ g) 0
  apply Classical.byContradiction
  intro no
  apply nr
  refine ⟨middle t,⟨t,h,fun y => g (dx _ y),rfl⟩,?_,?_⟩
  · rintro ⟨_,⟨x,m,rfl⟩,b⟩
    simp only [R,back x m] at b
    exact no ⟨x,m,middle_inj b⟩
  change prod P Q A (top 0 0 0) (middle t) = _
  rw [← (topSame (P := P) (Q := Q) com w _ ⟨t,rfl⟩).1]
  simp only [prod,middle,useTop,ite_eq_left hw,ew,gw,Grp.one_mul]
end Two
