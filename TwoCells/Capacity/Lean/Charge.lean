import Cuts
namespace Cell
open Bi Lift Lift.S Layers
open scoped Classical
variable {G B : Type} [Grp G] {P : Nat → Nat → Prop} {Q : Nat → Nat → G} {A : Act G}
    {D H X Y : Nat → Prop} {a b p q r s L J : Nat} {E : Prop}

def marked (s : Slot G) := if s.1 then mid s.2.1.2 s.2.2 s.2.1.1 else mid s.2.1.1 s.2.2 s.2.1.2

theorem touches (cover : ∀ l j, P l j → H l ∨ D j)
    (lc : ∀ t j, A.dom t j → X (A.a t j) → D j)
    (rc : ∀ t l, A.ran t l → Y (A.b t l) → H l)
    {i m : Nat} {g : G} (u : X i) (v : Y m)
    {l r} (p : prod P Q A l r=mid i g m) :
    ∃ w : Slot G, Slots D H X Y w ∧ (if w.1 then r else l) = marked w := by
  cases l <;> cases r <;> simp only [prod,base] at p <;> first | cases p | skip
  · rename_i t z k j y m'
    split at p <;> try contradiction
    obtain ⟨rfl,rfl,rfl⟩ := mid.inj p
    exact ⟨(true,(m',j),y),.inr ⟨rfl,v,lc _ _ (by assumption) u⟩,rfl⟩
  · rename_i i' x l' t z k
    split at p <;> try contradiction
    obtain ⟨rfl,rfl,rfl⟩ := mid.inj p
    exact ⟨(false,(i',l'),x),.inl ⟨rfl,u,rc _ _ (by assumption) v⟩,rfl⟩
  rename_i i' x l' j y m'
  split at p <;> try contradiction
  obtain ⟨rfl,rfl,rfl⟩ := mid.inj p
  rcases cover l' j (by assumption) with h|h
  · exact ⟨(false,(i',l'),x),.inl ⟨rfl,u,h⟩,rfl⟩
  exact ⟨(true,(m',j),y),.inr ⟨rfl,v,h⟩,rfl⟩

variable [Numbered G] [Numbered B] {o : B}

theorem cut (cm : HasCM (Floor.mul o P Q A))
    (cover : ∀ l j, P l j → H l ∨ D j)
    (lc : ∀ t j, A.dom t j → X (A.a t j) → D j)
    (rc : ∀ t l, A.ran t l → Y (A.b t l) → H l)
    (sd : Sz D a) (sh : Sz H b) (sx : Sz X p) (sy : Sz Y q) : p*q ≤ p*b+q*a := by
  letI : Inhabited G := ⟨Grp.one⟩
  obtain ⟨l,r,u,v,h⟩ := rawNecessary X Y (forget ((Floor.bridge o).mp cm))
  let R := fun (t : Item G) (w : Slot G) =>
    (if w.1 then r else l) t.1.1 t.2 t.1.2 = marked w
  apply Nat.le_of_mul_le_mul_right _ ((labels G).pos (x := Grp.one) trivial)
  apply (areaSize G sx sy).select (slotSize G sd sh sx sy) (R := R)
  · rintro ⟨⟨i,m⟩,g⟩ z
    obtain ⟨w,p,e⟩ := touches cover lc rc z.1 z.2 (h i g m z.1 z.2)
    exact ⟨w,p,by unfold R; cases t : w.1 <;> simp [t] at e ⊢ <;> exact e⟩
  rintro ⟨⟨i,m⟩,g⟩ ⟨⟨j,n⟩,e⟩ w a b y z
  unfold R at y z
  have eq := y.trans z.symm
  split at eq
  · obtain ⟨rfl,rfl,rfl⟩ := v a b eq; rfl
  obtain ⟨rfl,rfl,rfl⟩ := u a b eq; rfl

noncomputable def bonus (E live : Prop) (a b p q : Nat) :=
  if E then (if live then min a b else min p q) else 0

def Test (A : Act G) (D H : Nat → Prop) (J : Nat) (E : Prop) (a b : Nat) :=
  ∀ X Y r s, Sz X r → Sz Y s → (∀ i, X i → U A D i) → (∀ m, Y m → V A H m) →
    r*s ≤ a*b + bonus E (Hit A J) a b (a+r) (b+s)

omit [Grp G] [Numbered G] in
theorem arith {k : Nat} :
    (a+r)*(b+s) ≤ (a+r)*b+(b+s)*a+k ↔ r*s ≤ a*b+k := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm b a,Nat.mul_comm s a]; omega

theorem necessary (t : Shape P D H L J E) (d : Sz D a) (h : Sz H b)
    (c : Law P Q A) (ml : Many A) (mr : ManyR A) (sync : E → (Hit A J ↔ EndHit A L))
    (cm : HasCM (Floor.mul o P Q A)) : Test A D H J E a b := by
  intro I K r s si sk ui vk
  let X := fun i => D i ∨ I i
  let Y := fun m => H m ∨ K m
  have sx : Sz X (a+r) := d.join si (fun i p q => (ui _ q).1 p)
  have sy : Sz Y (b+s) := h.join sk (fun i p q => (vk _ q).1 p)
  have guardA := sealedAxes t d h c ml mr sync
  have cl (z j) (u : A.dom z j) (x : X (A.a z j)) : D j :=
    guardA.col z j u (x.resolve_right fun i => (ui _ i).2 ⟨z,j,u,rfl⟩)
  have cr (z i) (u : A.ran z i) (y : Y (A.b z i)) : H i :=
    guardA.row z i u (y.resolve_right fun m => (vk _ m).2 ⟨z,i,u,rfl⟩)
  rw [← arith]
  by_cases e : E
  · have left (l j) (z : P l j) : plus H L l ∨ D j := by
      rcases (t.eq l j).mp z with r|r|r
      · exact .inl (.inl r)
      · exact .inr r
      exact .inl (.inr r.2.1)
    have right (l j) (z : P l j) : H l ∨ plus D J j := by
      rcases (t.eq l j).mp z with r|r|r
      · exact .inl r
      · exact .inr (.inl r)
      exact .inr (.inr r.2.2)
    by_cases w : Hit A J
    · have g := (sync e).mp w
      have ext := activeAxes t c e w g guardA
      have sx' := sx.extra J (fun z => z.elim t.col fun i => (ui _ i).2 w)
      have sy' := sy.extra L (fun z => z.elim t.row fun i => (vk _ i).2 g)
      have ca := cut cm left cl (fun z i u y => ext.row z i u
        (y.imp_left fun l => l.resolve_right fun v => (vk _ v).2 ⟨z,i,u,rfl⟩))
        d (h.extra L t.row) sx sy'
      have cb := cut cm right (fun z j u x => ext.col z j u
        (x.imp_left fun l => l.resolve_right fun v => (ui _ v).2 ⟨z,j,u,rfl⟩)) cr
        (d.extra J t.col) h sx' sy
      simp only [Nat.mul_succ,Nat.succ_mul] at ca cb
      simp only [bonus,ite_eq_left e,ite_eq_left w]; omega
    have pa := cut cm left cl (fun z i u y => .inl (cr z i u y)) d (h.extra L t.row) sx sy
    have pb := cut cm right (fun z j u x => .inl (cl z j u x)) cr (d.extra J t.col) h sx sy
    simp only [Nat.mul_succ] at pa pb
    simp only [bonus,ite_eq_left e,ite_eq_right w]; omega
  simp only [bonus,ite_eq_right e,Nat.add_zero]
  exact cut cm (fun l j z => by simpa [e] using (t.eq l j).mp z) cl cr d h sx sy
end Cell
