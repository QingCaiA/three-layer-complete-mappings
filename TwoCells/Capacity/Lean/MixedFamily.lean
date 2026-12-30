import TwoCells
namespace Two
open Bi Lift Lift.S Layers Cell
open scoped Classical
variable {G B : Type} {X Y D H I J : Nat → Prop} {a b p q r s k u v n : Nat}

def mix (a l j : Nat) := l=0 ∨ j<a ∨ (l=2 ∧ j=a+1) ∨ (l=1 ∧ j=a)

def fold (G : Type) [Grp G] (a n : Nat) : Act G where
  dom _ _ := True
  ran _ _ := True
  a _ j := if j=a+1 then a+2 else j
  b _ l := if 2≤l ∧ l<n then n else l
  u _ _ := Grp.one
  v _ _ := Grp.one

theorem compatible (G : Type) [Grp G] (a : Nat) (hn : 4 ≤ n) :
    Law (mix a) (unitQ G) (fold G a n) := by
  constructor
  · intros; exact ⟨fun _ => ⟨trivial,trivial⟩,fun _ => trivial⟩
  · intro t s j _; refine ⟨?_,(Grp.one_mul _).symm⟩
    simp only [fold]; split <;> simp_all
  · intros; exact ⟨fun _ => ⟨trivial,trivial⟩,fun _ => trivial⟩
  · intro t s l _; refine ⟨?_,(Grp.one_mul _).symm⟩
    simp only [fold]; split <;> simp_all
  · intro t l j
    simp only [fold,mix,true_and]
    split <;> split <;> omega
  intros; rfl

theorem threshold (G : Type) [Grp G] [Numbered G] [Numbered B] (o : B)
    (ha : 2 ≤ a) (hn : a+2 ≤ n) :
    HasCM (Floor.mul o (mix a) (unitQ G) (fold G a n)) ↔ n≤2*a+5 := by
  let D := fun j => j<a
  have c := compatible G a (show 4≤n by omega)
  have d : Shape (mix a) D baseAxis 2 (a+1) 1 a := by
    constructor
    · unfold Edge mix baseAxis D; omega
    · unfold Edge mix baseAxis D; omega
    exact fun _ _ => id
  have h := d.patch (Sz.range a) sing (by omega) (by omega)
    (fun _ _ w => .inl w) (fun _ _ w => .inr (.inl w))
  have left (i) : Hit (fold G a n) i ↔ i≠a+1 := by
    constructor
    · rintro ⟨t,j,_,rfl⟩; simp only [fold]; split <;> omega
    intro e; exact ⟨(0,0,0),i,trivial,by simp [fold,e]⟩
  have right (i) : EndHit (fold G a n) i ↔ i<2 ∨ n≤i := by
    constructor
    · rintro ⟨t,j,_,rfl⟩; simp only [fold]; split <;> omega
    intro e; exact ⟨(0,0,0),i,trivial,by simp only [fold]; split <;> omega⟩
  have u : Sz (U (fold G a n) D) 1 :=
    ⟨[a+1],by simp,fun i => by simp [U,D,left]; omega,rfl⟩
  have v : Sz (V (fold G a n) baseAxis) (n-2) := by
    have s := (Sz.range (n-2)).map (f := fun i => i+2) (fun _ _ _ _ h => Nat.add_right_cancel h)
    refine s.rel ?_
    intro i
    simp only [V,baseAxis,right,img]
    constructor
    · rintro ⟨j,p,rfl⟩; omega
    intro z; exact ⟨i-2,by omega,by omega⟩
  have w : Window.Common (fold G a n) := fun _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [oriented o d h c w u v (by omega)]
  simp [Test,sum,weight,X0,Y0,D,baseAxis,U,V,left,right,show ¬n≤2 by omega,
    show ¬n≤1 by omega,Nat.succ_mul,Nat.mul_comm (n-2) a,Nat.add_mul,Nat.mul_add]
  omega

theorem borderline (G : Type) [Grp G] [Numbered G] [Numbered B] (o : B) (ha : 2≤a) :
    HasCM (Floor.mul o (mix a) (unitQ G) (fold G a (2*a+5))) ∧
    ¬ HasCM (Floor.mul o (mix a) (unitQ G) (fold G a (2*a+6))) := by
  rw [threshold G o ha (by omega), threshold G o ha (by omega)]; omega
end Two
