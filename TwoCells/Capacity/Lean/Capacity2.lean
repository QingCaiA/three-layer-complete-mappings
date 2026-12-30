import TwoBounds
namespace Two
open Bi Lift Lift.S Layers Cell
open scoped Classical
variable {G B : Type} {X Y D H I J : Nat → Prop} {a b p q r s k u v n : Nat}

variable {P : Nat → Nat → Prop} {l j m : Nat}

def Test (X Y : Nat → Prop) (a b p q l j m n : Nat) :=
  let k := p*q-(p*b+q*a)
  k ≤ sum Y a p l m ∧ k ≤ sum X b q j n ∧
    (Y l → ¬ Y m → ¬ X n → k ≤ p+b+1) ∧
    (Y m → ¬ Y l → ¬ X j → k ≤ p+b+1)

theorem sumFlip (Y : Nat → Prop) (a p l m : Nat) : sum Y a p l m=sum Y a p m l := by
  by_cases h : l=m
  · rw [h]
  simp [sum,h,Ne.symm h,Nat.add_comm]

theorem Test.swap (h : Test X Y a b p q l j m n) : Test X Y a b p q m n l j := by
  obtain ⟨e,r,s,t⟩ := h
  exact ⟨by rw [sumFlip]; exact e,by rw [sumFlip]; exact r,t,s⟩

theorem Caps.swap (h : Caps Y a p l m u v) : Caps Y a p m l v u := by
  obtain ⟨e,r,s,t,w,g⟩ := h
  exact ⟨r,e,fun z => by rw [Nat.add_comm]; exact s z.symm,w,t,fun z k => by
    subst m; rw [Nat.add_comm]; exact g rfl k⟩

theorem caps (ap : a≤p) (u1 : u ≤ weight Y a p l) (v1 : v ≤ weight Y a p m)
    (w : u+v ≤ sum Y a p l m) : Caps Y a p l m u v := by
  have x (l) : weight Y a p l ≤ p := by unfold weight; split <;> omega
  have h (e : l=m) : u+v ≤ weight Y a p l := by simpa [sum,e] using w
  exact ⟨Nat.le_trans u1 (x l),Nat.le_trans v1 (x m),fun e => Nat.le_trans (h e) (x l),
    fun n => by simpa [weight,n] using u1,fun n => by simpa [weight,n] using v1,
    fun e n => by simpa [weight,n] using h e⟩

theorem ordinary (sx : Sz X p) (sy : Sz Y q) (two : 2≤p) (pq : p≤q)
    (big : p<k → 4≤q) (ap : a≤p) (bq : b≤q) (d : Shape P D H l j m n)
    (lmax : k ≤ sum Y a p l m) (rmax : k ≤ sum X b q j n)
    (sumok : k ≤ min (weight Y a p l) (weight X b q j) +
      min (weight Y a p m) (weight X b q n)) :
    ∃ d, Plan P X Y D H a b p q k d := by
  let u := min k (min (weight Y a p l) (weight X b q j))
  let v := k-u
  have eq : k=u+v := by unfold v u; omega
  have left : Caps Y a p l m u v :=
    caps ap (by unfold u; omega) (by unfold v u; omega) (eq ▸ lmax)
  have right : Caps X b q j n u v :=
    caps bq (by unfold u; omega) (by unfold v u; omega) (eq ▸ rmax)
  by_cases h : v≤u
  · exact flat sx sy two pq big d.one d.other left right eq h
  exact flat sx sy two pq big d.other d.one left.swap right.swap (by omega) (by omega)

theorem mixed (sx : Sz X p) (sy : Sz Y q) (pq : p≤q)
    (ap : a<p) (hb : 0<b) (d : Shape P D H l j m n)
    (lmax : k ≤ sum Y a p l m) (rmax : k ≤ sum X b q j n)
    (miss : Y l) (cold : X j) (live : ¬ Y m) (hot : ¬ X n)
    (eq : k=p*q-(p*b+q*a)) (large : p+min a b < k) (fee : k≤p+b+1) :
    ∃ d, Plan P X Y D H a b p q k d := by
  have ne : l≠m := fun e => live (e ▸ miss)
  have neq : j≠n := fun e => hot (e ▸ cold)
  simp only [sum,weight,ite_eq_right ne,ite_eq_left miss,ite_eq_right live] at lmax
  simp only [sum,weight,ite_eq_right neq,ite_eq_left cold,ite_eq_right hot] at rmax
  have h : b+4≤q := by
    apply Classical.byContradiction; intro no
    have e : p=a+1 := by omega
    rw [e,Nat.succ_mul,Nat.mul_comm a q] at eq
    have v := Nat.mul_le_mul_left p hb
    rw [Nat.mul_one,e] at v
    omega
  exact spare sx sy hb (by omega) (by omega) ap h d.one d.other live hot miss cold (by omega)

theorem create (sx : Sz X p) (sy : Sz Y q) (pq : p≤q)
    (da : 0<a) (hb : 0<b) (d : Shape P D H l j m n)
    (eq : k=p*q-(p*b+q*a)) (pos : 0<k)
    (pairing : l≠m → j≠n → (Y l ↔ X j) ∧ (Y m ↔ X n))
    (test : Test X Y a b p q l j m n) :
    ∃ d, Plan P X Y D H a b p q k d := by
  have ap : a<p := by
    apply Nat.lt_of_not_ge; intro h
    have t := Nat.mul_le_mul_left q h; rw [Nat.mul_comm q p] at t; omega
  have bq : b<q := by
    apply Nat.lt_of_not_ge; intro h
    have t := Nat.mul_le_mul_left p h; omega
  have big : p<k → 4≤q := by
    intro w
    have x := Nat.mul_le_mul_left p hb
    have y := Nat.mul_le_mul_left q da
    rw [Nat.mul_one] at x y
    apply Classical.byContradiction; intro no
    have t := Nat.mul_le_mul_left p (show q≤3 by omega)
    omega
  obtain ⟨x,y,z,w⟩ := test
  rw [← eq] at x y z w
  have all := ordinary sx sy (by omega) pq big (Nat.le_of_lt ap) (Nat.le_of_lt bq) d x y
  by_cases u : l=m
  · subst m
    apply all
    simp [sum] at x
    unfold sum at y; split at y <;> omega
  by_cases v : j=n
  · subst n
    apply all
    simp [sum] at y
    unfold sum at x; split at x <;> omega
  obtain ⟨r,s⟩ := pairing u v
  by_cases l' : Y l
  · by_cases m' : Y m
    · apply all
      simp [sum,weight,u,l',m',r.mp l',s.mp m'] at x ⊢; omega
    have f := mt s.mpr m'
    by_cases m : p+min a b<k
    · exact mixed sx sy pq ap hb d x y l' (r.mp l') m' f eq m (z l' m' f)
    apply all
    simp [weight,l',r.mp l',m',f]; omega
  have f := mt r.mpr l'
  by_cases m' : Y m
  · by_cases v : p+min a b<k
    · rw [sumFlip] at x y
      exact mixed sx sy pq ap hb d.swap x y m' (s.mp m') l' f eq v (w m' l' f)
    apply all
    simp [weight,l',m',f,s.mp m']; omega
  have g := mt s.mpr m'
  apply all
  simp [sum,weight,u,v,l',m',f,g] at x y ⊢
  omega
end Two
