import Capacity2
namespace Two
open Bi Lift Lift.S Layers Cell
open scoped Classical
variable {G B : Type} {X Y D H I J : Nat → Prop} {a b p q r s k u v n : Nat}
variable [Grp G] [Numbered G] {A : Act G} {P : Nat → Nat → Prop} {Q : Nat → Nat → G}

variable [Numbered B] {l j m : Nat}

omit [Grp G] [Numbered G] in
theorem coreSize (d : Sz D a) (h : Sz H b)
    (x : Sz (U A D) r) (y : Sz (V A H) s) :
    Sz (X0 A D) (a+r) ∧ Sz (Y0 A H) (b+s) :=
  ⟨d.join x (fun _ t v => v.1 t),h.join y (fun _ t v => v.1 t)⟩

omit [Grp G] [Numbered G] in
theorem ample (d : Sz D a) (h : Sz H b)
    (x : Sz (U A D) r) (y : Sz (V A H) s) : Many A ∧ ManyR A := by
  obtain ⟨u,v⟩ := coreSize d h x y
  obtain ⟨i,t⟩ := u.bound
  obtain ⟨j,w⟩ := v.bound
  constructor
  · intro n; exact ⟨n+i+1,by omega,outsideX _ fun g => by have := t _ g; omega⟩
  intro n
  obtain ⟨z,m,l,e⟩ := outsideY (A := A) (H := H) (n+j+1) (fun g => by have := w _ g; omega)
  exact ⟨z,m,by omega,l⟩

theorem oriented (o : B) (d : Shape P D H l j m n) (h : Patch P D H a b)
    (c : Law P Q A) (w : Window.Common A)
    (x : Sz (U A D) r) (y : Sz (V A H) s) (pq : a+r≤b+s) :
    HasCM (Floor.mul o P Q A) ↔ Test (X0 A D) (Y0 A H) a b (a+r) (b+s) l j m n := by
  obtain ⟨sx,sy⟩ := coreSize h.sd h.sh x y
  obtain ⟨ml,mr⟩ := ample h.sd h.sh x y
  obtain ⟨u,v⟩ := uniforms w
  have f := (patchSeal h c ml mr u v).1
  constructor
  · intro cm
    exact ⟨boundL d c w f h.sd h.sh sx sy cm,boundR d c w f h.sd h.sh sx sy cm,
      fun z e g => crossBound d c w f h.sd h.sh sx sy cm e g (fun eq => e (eq ▸ z)),
      fun z e g => crossBound d.swap c w f h.sd h.sh sx sy cm e g (fun eq => e (eq ▸ z))⟩
  intro test
  let k := (a+r)*(b+s)-((a+r)*b+(b+s)*a)
  by_cases g : 0<k
  · obtain ⟨z,e⟩ := create sx sy pq h.da h.hb d rfl g (fun t v =>
      ⟨paired d c w f t v,paired d.swap c w f (Ne.symm t) (Ne.symm v)⟩) test
    exact deploy o h c w sx sy (fun _ => .inl) (fun _ => .inl) outsideX outsideY
      (fun _ z => z.imp_right fun a => .inl a.2) (fun _ z => z.imp_right fun a => .inl a.2) rfl e
  have ok : r*s≤a*b+0 := arith.mp (by unfold k at g; omega)
  exact grant o h.toBorder c d.one.2.2 d.one.2.1 x y ok (Nat.zero_le _) (Nat.zero_le _)
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (fun _ => d.one.1)

def Check (A : Act G) (D H : Nat → Prop) (a b r s l j m n : Nat) :=
  if a+r≤b+s then Test (X0 A D) (Y0 A H) a b (a+r) (b+s) l j m n
  else Test (Y0 A H) (X0 A D) b a (b+s) (a+r) j l n m

theorem finite (o : B) (d : Shape P D H l j m n) (h : Patch P D H a b)
    (c : Law P Q A) (w : Window.Common A)
    (x : Sz (U A D) r) (y : Sz (V A H) s) :
    HasCM (Floor.mul o P Q A) ↔ Check A D H a b r s l j m n := by
  unfold Check
  split
  · exact oriented o d h c w x y (by assumption)
  obtain ⟨C⟩ := Compact.Transpose.pairing
  let F := Mirror.act C A
  have f : Window.Common F := by
    intro t s
    obtain ⟨u,v,i,j,l,r⟩ := w (Mirror.swapT C t) (Mirror.swapT C s)
    simp only [F,Mirror.act,u,v,i,j,l,r,and_self]
  have e : U F H = V A H := by
    funext i
    apply propext
    unfold U V F
    rw [Mirror.hit,← endIff]
  have g : V F D = U A D := by
    funext i
    apply propext
    unfold V U F
    rw [endIff,Mirror.miss,Classical.not_not]
  have p := d.turn.patch h.sh h.sd h.hb h.da (fun i t => h.right t i) (fun i t => h.left t i)
  have t := oriented o d.turn p (Mirror.law C c) f (e.symm ▸ y : Sz (U F H) s)
    (g.symm ▸ x : Sz (V F D) r) (by omega)
  have u : X0 F H=Y0 A H := by unfold X0 Y0; rw [e]
  have v : Y0 F D=X0 A D := by unfold X0 Y0; rw [g]
  rw [Mirror.finiteCM C o o]
  change HasCM _ ↔ Test (Y0 A H) (X0 A D) _ _ _ _ _ _ _ _
  rw [← u,← v]
  exact t

def Criterion (A : Act G) (D H : Nat → Prop) (a b l j m n : Nat) :=
  Many A ∧ ManyR A ∧ ((∀ i, ¬ U A D i) ∨ (∀ i, ¬ V A H i) ∨
    ∃ r s, Sz (U A D) r ∧ Sz (V A H) s ∧ Check A D H a b r s l j m n)

/-- The all-branch statement uses the original multiplication and no preselection. -/
theorem result (o : B) (d : Shape P D H l j m n)
    (sd : Sz D a) (sh : Sz H b) (da : 0<a) (hb : 0<b)
    (left : ∀ i t, H i → P i t) (right : ∀ i t, D t → P i t)
    (c : Law P Q A) (w : Window.Common A) :
    (∃ F : Compact.F G B → Compact.F G B, Function.Bijective F ∧
       Function.Bijective (fun x => Floor.mul o P Q A x (F x))) ↔
      Criterion A D H a b l j m n := by
  have h := d.patch sd sh da hb left right
  constructor
  · intro cm
    obtain ⟨ml,mr,e⟩ := (allPatches o h c w).mp cm
    refine ⟨ml,mr,e.imp_right (Or.imp_right ?_)⟩
    rintro ⟨u,v,_⟩
    obtain ⟨r,x⟩ := sizeNat u
    obtain ⟨s,y⟩ := sizeNat v
    exact ⟨r,s,x,y,(finite o d h c w x y).mp cm⟩
  rintro ⟨ml,mr,u|v|⟨_,_,x,y,t⟩⟩
  · exact noMissLeft o h.toBorder c mr u
  · exact noMissRight o h.toBorder c ml v
  exact (finite o d h c w x y).mpr t
end Two
