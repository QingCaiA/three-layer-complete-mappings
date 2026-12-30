import T2Cell
namespace Two
open Bi Lift Lift.S Layers Cell
open scoped Classical
variable {G B : Type} {X Y D H I J : Nat → Prop} {a b p q r s k u v n : Nat}

theorem rectDouble {x y : Nat} (xp : x ≤ p) (yq : y ≤ q)
    (da : 0 < a) (hb : 0 < b)
    (need : x*b+y*a < x*y) (ok : p*q ≤ p*b+q*a+k)
    (rr : 2 ≤ p-a) (ss : 2 ≤ q-b) :
    x*y+2*(p-x)+2*(q-y) ≤ x*b+y*a+k := by
  have xa : a < x := Nat.lt_of_not_ge fun z => by
    have h := Nat.mul_le_mul_left y z
    rw [Nat.mul_comm y x] at h; omega
  have yb : b < y := Nat.lt_of_not_ge fun z => by
    have h := Nat.mul_le_mul_left x z; omega
  have part (x y p q a b : Nat) (i : x ≤ p) (j : y ≤ q)
      (l : a+2 ≤ x) (t : b+2 ≤ q) (z : p*q ≤ p*b+q*a+k) :
      x*y+2*(p-x)+2*(q-y) ≤ x*b+y*a+k := by
    have m := Nat.mul_le_mul_left (p-x) t
    have g := Nat.mul_le_mul_left (q-y) l
    have i1 := Nat.mul_le_mul_right q i
    have i2 := Nat.mul_le_mul_right b i
    have j1 := Nat.mul_le_mul_right x j
    have j2 := Nat.mul_le_mul_right a j
    simp only [Nat.mul_add,Nat.sub_mul,Nat.mul_comm _ 2] at m g
    rw [Nat.mul_comm q x,Nat.mul_comm y x] at j1 g
    omega
  by_cases w : a+2 ≤ x
  · exact part x y p q a b xp yq w (by omega) ok
  by_cases z : b+2 ≤ y
  · rw [Nat.mul_comm x y,Nat.add_comm (x*b), Nat.add_right_comm]
    exact part y x q p b a yq xp z (by omega) (by rw [Nat.mul_comm q p,Nat.add_comm (q*a)]; exact ok)
  rw [show x=a+1 by omega,show y=b+1 by omega] at need
  simp only [Nat.succ_mul,Nat.mul_succ,Nat.mul_comm b a] at need
  have t := Nat.mul_le_mul_left a hb
  rw [Nat.mul_one] at t
  omega

theorem costPair {x y : Nat} (xp : x ≤ p) (yq : y ≤ q)
    (da : 0 < a) (hb : 0 < b) (need : x*b+y*a < x*y)
    (eq : k=p*q-(p*b+q*a)) :
    x*y + (if k ≤ p then p-x else 2*(p-x)) +
      (if k ≤ q then q-y else 2*(q-y)) ≤ x*b+y*a+k := by
  have ok : p*q ≤ p*b+q*a+k := by omega
  have cond (a b x y p q : Nat) (xp : x ≤ p) (yq : y ≤ q)
      (ok : p*q ≤ p*b+q*a+k) (need : x*b+y*a < x*y)
      (z : a+1=p) : x*y+2*(p-x)+(q-y) ≤ x*b+y*a+k := by
    have h : x=p := by
      apply Classical.byContradiction; intro h
      have t := Nat.mul_le_mul_left y (show x ≤ a by omega)
      rw [Nat.mul_comm y x] at t; omega
    rw [h,Nat.sub_self,Nat.mul_zero]
    have t := rectCost (Nat.le_refl p) yq (h ▸ need) ok
    simpa using t
  have xa : a < p := by
    apply Nat.lt_of_not_ge; intro z
    have t := Nat.mul_le_mul_left y (Nat.le_trans xp z)
    rw [Nat.mul_comm y x] at t; omega
  have yb : b < q := by
    apply Nat.lt_of_not_ge; intro z
    have t := Nat.mul_le_mul_left x (Nat.le_trans yq z); omega
  by_cases e : p=a+1
  · have h : k ≤ q := by
      rw [e,Nat.succ_mul,Nat.mul_comm a q] at eq; omega
    have t := cond a b x y p q xp yq ok need e.symm
    split <;> (try split) <;> omega
  by_cases f : q=b+1
  · have h : k ≤ p := by rw [f,Nat.mul_succ] at eq; omega
    have t := cond b a y x q p yq xp
      (by rw [Nat.mul_comm q p,Nat.add_comm (q*a)]; exact ok)
      (by rw [Nat.mul_comm y x,Nat.add_comm (y*a)]; exact need) f.symm
    rw [Nat.mul_comm y x] at t
    split <;> (try split) <;> omega
  have t := rectDouble xp yq da hb need ok (by omega) (by omega)
  split <;> (try split) <;> omega

def Lines (Z : Item G → Prop) (d : Item G → Nat) (light : Prop) :=
  ∃ f : Item G → G, ∃ t : Item G → Prop, ∀ i j, Z i → Z j →
    d i = d j → f i = f j → (light ∨ (t i ↔ t j)) → i=j

variable [Numbered G] {Z U : Item G → Prop}
theorem lost {d : Item G → Nat} {x : Nat}
    (line : Lines Z d (k ≤ p)) (su : Sz U n) (sx : Sz X (p-x))
    (inside : ∀ i, U i → Z i ∧ X (d i)) :
    n ≤ (if k ≤ p then p-x else 2*(p-x))*Numbered.size G := by
  obtain ⟨f,t,h⟩ := line
  let F := fun i => (d i,f i)
  have aux {S : Item G → Prop} {a} (sz : Sz S a) (sub : ∀ i, S i → U i)
      (ok : ∀ i j, S i → S j → k ≤ p ∨ (t i ↔ t j)) :
      a ≤ (p-x)*Numbered.size G :=
    sz.compare (sx.rect (labels G)) (f := F)
      ⟨fun i r => ⟨(inside i (sub i r)).2,trivial⟩,fun i j m l e =>
        h i j (inside i (sub i m)).1 (inside j (sub j l)).1
          (Prod.mk.inj e).1 (Prod.mk.inj e).2 (ok _ _ m l)⟩
  split
  · exact aux su (fun _ => id) (fun _ _ _ _ => .inl (by assumption))
  obtain ⟨c,b,u,v,e⟩ := su.part t
  have i := aux u (fun _ => And.left) (fun _ _ m l => .inr ⟨fun _ => l.2,fun _ => m.2⟩)
  have j := aux v (fun _ => And.left) (fun _ _ m l =>
    .inr ⟨fun z => (m.2 z).elim,fun z => (l.2 z).elim⟩)
  rw [Nat.mul_assoc]; omega

theorem doubleHall [Grp G] (sx : Sz X p) (sy : Sz Y q) (sd : Sz D a) (sh : Sz H b)
    (da : 0<a) (hb : 0<b) (eq : k=p*q-(p*b+q*a))
    (sz : Sz Z (k*Numbered.size G)) (zw : ∀ t, Z t → Area X Y t)
    (left : Lines Z (fun t => t.1.1) (k≤p)) (right : Lines Z (fun t => t.1.2) (k≤q)) :
    OneSlot D H (DropSet X Y Z) := by
  apply hallSlots sx sy sd sh (fun _ w => w.1)
  intro I J W x y n si sj sw uw
  obtain ⟨x',ci⟩ := sx.someSub (X' := fun i => I i ∧ X i) fun _ h => h.2
  obtain ⟨y',cj⟩ := sy.someSub (X' := fun i => J i ∧ Y i) fun _ h => h.2
  let I' := fun i => I i ∧ X i
  let J' := fun j => J j ∧ Y j
  have wi (t) (h : W t) : Area I' J' t ∧ ¬ Z t :=
    ⟨⟨⟨(uw t h).2.1,(uw t h).1.1.1⟩,⟨(uw t h).2.2,(uw t h).1.1.2⟩⟩,(uw t h).1.2⟩
  apply Nat.le_trans _ (Nat.mul_le_mul_right (Numbered.size G) (Nat.add_le_add
    (Nat.mul_le_mul_right b (ci.sub si (fun _ h => h.1)))
    (Nat.mul_le_mul_right a (cj.sub sj (fun _ h => h.1)))))
  have small := areaSize G ci cj
  by_cases h : x'*y' ≤ x'*b+y'*a
  · exact Nat.le_trans (sw.sub small (fun t u => (wi t u).1)) (Nat.mul_le_mul_right _ h)
  have cost := costPair (ci.sub sx (fun _ h => h.2)) (cj.sub sy (fun _ h => h.2))
    da hb (Nat.lt_of_not_ge h) eq
  have M := Nat.mul_le_mul_right (Numbered.size G) cost
  simp only [Nat.add_mul] at M
  obtain ⟨i,j,u,v,e⟩ := sz.part (fun t => I' t.1.1)
  obtain ⟨m,z,f,g,w⟩ := u.part (fun t => J' t.1.2)
  have l := lost left v (sx.rest ci (fun _ => And.right))
    (fun t a => ⟨a.1,(zw t a.1).1,a.2⟩)
  have r := lost right g (sy.rest cj (fun _ => And.right))
    (fun t a => ⟨a.1.1,(zw t a.1.1).2,a.2⟩)
  have both := (sw.join f (fun t a b => (wi t a).2 b.1.1)).sub small
    (fun t q => q.elim (fun d => (wi t d).1) (fun d => ⟨d.1.2,d.2⟩))
  rw [Nat.add_mul]
  omega
end Two
