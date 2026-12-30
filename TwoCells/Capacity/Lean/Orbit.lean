import Action
import Cancel
namespace Bi
open Layers Lift Lift.S
open scoped Classical

variable {G : Type}

def Hit (A : Act G) (i : Nat) : Prop := ∃ t j, A.dom t j ∧ A.a t j = i

def MissEnd (A : Act G) (m : Nat) : Prop := ∀ t l, A.ran t l → A.b t l ≠ m

def Gaps (A : Act G) : Prop := ∀ d, ∃ m, d < m ∧ MissEnd A m

def Reach (A : Act G) (i j : Nat) : Prop :=
  ∀ n, ∃ t : T, n < code (t.1,code t.2) ∧ A.dom t j ∧ A.a t j = i

def Edge (P : Nat → Nat → Prop) (A : Act G) (i j : Nat) : Prop :=
  Grid.Deep P j ∨ Reach A i j

def Hall (P : Nat → Nat → Prop) (A : Act G) : Prop :=
  ∀ X : Nat → Prop, (∃ b, ∀ i, X i → i ≤ b) →
    Count.FitsIn X (fun j => Grid.Deep P j ∨ ∃ i, X i ∧ Reach A i j)

theorem reaches {A : Act G} {i j : Nat} (h : Reach A i j) : Hit A i := by
  obtain ⟨t,_,d,a⟩ := h 0
  exact ⟨t,j,d,a⟩

theorem codeBig (x n : Nat) : n < code (x,code (n+1,0)) := by
  have basic (a b : Nat) : b ≤ code (a,b) ∧ a ≤ code (a,b) := by
    by_cases z : a+b = 0
    · unfold code; omega
    have h := Nat.mul_le_mul (Nat.le_refl (a+b)) (show 1 ≤ a+b from by omega)
    simp only [code]
    simp only [Nat.mul_one] at h
    omega
  have h := (basic x (code (n+1,0))).1
  have := (basic (n+1) 0).2
  omega

variable [Grp G] {P : Nat → Nat → Prop} {q : Nat → Nat → G} {A : Act G}

theorem fixedAbundant (c : Law P q A) {i : Nat} (hi : Hit A i) :
    ∀ n, ∃ t : T, n < code (t.1,code t.2) ∧ A.dom t i ∧ A.a t i = i ∧ A.u t i = Grp.one := by
  obtain ⟨s,j,d,rfl⟩ := hi
  intro n
  let t : T := (s.1,n+1,0)
  have d' : A.dom (mulT t s) j := d
  obtain ⟨a,u⟩ := c.left t s j d'
  refine ⟨t,codeBig _ _,((c.ld _ _ _).mp d').2,a.symm,?_⟩
  change A.u s j = _ at u
  calc
    _ = A.u t (A.a s j) * A.u s j * Grp.inv (A.u s j) := by
      rw [Grp.assoc,Grp.mul_inv,Grp.mul_one]
    _ = Grp.one := by rw [← u,Grp.mul_inv]

theorem selfReach (c : Law P q A) {i} (h : Hit A i) : Reach A i i := by
  intro n
  obtain ⟨t,b,d,e,_⟩ := fixedAbundant c h n
  exact ⟨t,b,d,e⟩

theorem manyOfHit (c : Law P q A) {i j} (hj : Hit A j) (t : T)
    (d : A.dom t j) (e : A.a t j = i) : Reach A i j := by
  obtain ⟨s,k,p,rfl⟩ := hj
  intro n
  let r : T := (t.1,n+1,0)
  have f : A.dom (mulT r s) k := (c.ld t s k).mpr ⟨p,d⟩
  have u := (c.left r s k f).1
  have v := (c.left t s k f).1
  exact ⟨r,codeBig _ _,((c.ld _ _ _).mp f).2,u.symm.trans (v.trans e)⟩

theorem composeReach (c : Law P q A) {i j k} (hk : Hit A k)
    (x : Reach A i j) (y : Reach A j k) : Reach A i k := by
  obtain ⟨t,_,d,e⟩ := x 0
  obtain ⟨s,_,p,rfl⟩ := y 0
  have f := (c.ld t s k).mpr ⟨p,d⟩
  exact manyOfHit c hk _ f ((c.left _ _ _ f).1.trans e)

end Bi
