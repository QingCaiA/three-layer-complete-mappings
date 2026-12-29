import Board
namespace Cell
open Lift
open scoped Classical
variable {G : Type} [Grp G] [Numbered G] {X Y : Nat → Prop} {p q k : Nat}

structure Pack (X Y : Nat → Prop) (w : G) (k : Nat) (Z : Item G → Prop)
    (l r : Item G → G) : Prop where
  size : Sz Z (k*Numbered.size G)
  inside : ∀ t, Z t → Area X Y t
  left : MonoOn Z (fun t => (t.1.1,l t))
  right : MonoOn Z (fun t => (t.1.2,r t))
  mul : ∀ t, Z t → l t * w * r t = t.2

theorem emptyPack (X Y : Nat → Prop) (w : G) :
    Pack X Y w 0 (fun _ => False) (fun _ => Grp.one) (fun _ => Grp.one) := by
  refine ⟨?_,fun _ h => h.elim,fun _ _ h => h.elim,fun _ _ h => h.elim,fun _ h => h.elim⟩
  rw [Nat.zero_mul]
  exact Sz.empty

theorem packing (sx : Sz X p) (sy : Sz Y q) (kp : k ≤ p) (kq : k ≤ q)
    (two : k ≠ 0 → 2 ≤ q) (w : G) :
    ∃ Z l r, Pack X Y w k Z l r := by
  by_cases zero : k=0
  · subst k; exact ⟨_,_,_,emptyPack X Y w⟩
  have hq := two zero
  obtain ⟨I,vi,ii⟩ := (Sz.range k).embed sx kp
  obtain ⟨J,vj,ij⟩ := (Sz.range q).embed sy (Nat.le_refl q)
  obtain ⟨f,c,inj,weak⟩ := weakDiagonal G
  let rot := fun (flag : Bool) (i : Nat) => if flag then (if i+1=q then 0 else i+1) else i
  have small (d) (i) (a : i < k) : rot d i < q := by
    unfold rot; split <;> first | omega | split <;> omega
  have distinct (d e) (i) (a : i < k) (h : rot d i = rot e i) : d=e := by
    cases d <;> cases e <;> simp [rot] at * <;> split at h <;> omega
  have same (d) (i j) (a : i < k) (b : j < k) (h : rot d i = rot d j) : i=j := by
    cases d <;> simp [rot] at h <;> grind
  let E := fun t : Nat × G => t.1 < k ∧ True
  let F := fun t : Nat × G =>
    ((I t.1,J (rot (c t.2) t.1)),t.2 * f t.2)
  have unique : MonoOn E F := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h g z
    obtain ⟨⟨e,b⟩,d⟩ := Prod.mk.inj z |>.imp_left Prod.mk.inj
    have l : i=j := ii i j h.1 g.1 e
    subst j
    have r := ij _ _ (small (c x) i h.1) (small (c y) i g.1) b
    exact Prod.ext rfl (weak (Prod.ext d (distinct _ _ i h.1 r)))
  let Z := img E F
  let inv := fun t => if z : Z t then z.choose else (0,Grp.one)
  have back (u) (h : E u) : inv (F u)=u := by
    have z : Z (F u) := ⟨u,h,rfl⟩
    simp only [inv,dite_eq_left z]
    exact unique _ _ z.choose_spec.1 h z.choose_spec.2
  let l := fun t => (inv t).2 * Grp.inv w
  let r := fun t => f (inv t).2
  refine ⟨Z,l,r,((Sz.range k).rect (labels G)).map unique,?_,?_,?_,?_⟩
  · rintro _ ⟨t,h,rfl⟩
    exact ⟨vi _ h.1,vj _ (small _ _ h.1)⟩
  · rintro _ _ ⟨s,h,rfl⟩ ⟨t,b,rfl⟩ e
    simp only [l,back s h,back t b] at e
    exact congrArg F (Prod.ext (ii _ _ h.1 b.1 (Prod.mk.inj e).1) (rc (Prod.mk.inj e).2))
  · rintro _ _ ⟨s,h,rfl⟩ ⟨t,b,rfl⟩ e
    simp only [r,back s h,back t b] at e
    have d := inj (Prod.mk.inj e).2
    have z := ij _ _ (small (c s.2) _ h.1) (small (c t.2) _ b.1) (Prod.mk.inj e).1
    rw [d] at z
    exact congrArg F (Prod.ext (same _ _ _ h.1 b.1 z) d)
  rintro _ ⟨t,h,rfl⟩
  simp only [l,r,back t h,Grp.assoc,Grp.inv_mul,Grp.one_mul,F]
end Cell
