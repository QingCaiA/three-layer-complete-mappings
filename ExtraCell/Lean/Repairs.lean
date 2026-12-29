import Charge
import Packing
namespace Cell
open Bi Lift
open scoped Classical
variable {G : Type} {X Y H D : Nat → Prop} {a b L J k : Nat}
    {Z : Item G → Prop} {l r : Item G → G}

def leftUse (L : Nat) (l : Item G → G) (t : Item G) : Item G := ((t.1.1,L),l t)
def rightUse (J : Nat) (r : Item G → G) (t : Item G) : Item G := ((J,t.1.2),r t)

def Bills (X Y : Nat → Prop) (Z : Item G → Prop) (L J : Nat)
    (l r : Item G → G) (t : Item G) :=
  DropSet X Y Z t ∨ (¬ Y t.1.2 ∧ img Z (leftUse L l) t) ∨
    (¬ X t.1.1 ∧ img Z (rightUse J r) t)

theorem twoBills {U V : Item G → Prop} {f g : Item G → Slot G}
    (u : MonoOn U f) (v : MonoOn V g)
    (h : ∀ x y, U x → V y → f x ≠ g y) :
    MonoOn (fun t => U t ∨ V t) (fun t => if U t then f t else g t) := by
  intro x y a b e
  dsimp only at e
  split at e <;> split at e
  · exact u _ _ (by assumption) (by assumption) e
  · exact (h _ _ (by assumption) (b.resolve_left (by assumption)) e).elim
  · exact (h _ _ (by assumption) (a.resolve_left (by assumption)) e.symm).elim
  exact v _ _ (a.resolve_left (by assumption)) (b.resolve_left (by assumption)) e

theorem sumBills {U V : Item G → Prop} {f g : Item G → Slot G}
    (u : MonoOn U f) (v : MonoOn V g)
    (h : ∀ x y, U x → V y → f x ≠ g y)
    (p : ∀ t, U t → Pay D H t (f t)) (q : ∀ t, V t → Pay D H t (g t)) :
    OneSlot D H (fun t => U t ∨ V t) := by
  refine ⟨_,?_,twoBills u v h⟩
  intro t a; split
  · exact p _ (by assumption)
  exact q _ (a.resolve_left (by assumption))

variable [Grp G] [Numbered G] {w : G}

theorem repairs (d : Sz D a) (h : Sz H b) (z : Pack X Y w k Z l r)
    (ua : ¬ Y L → k ≤ a) (ub : ¬ X J → k ≤ b)
    (core : OneSlot D H (DropSet X Y Z)) : OneSlot D H (Bills X Y Z L J l r) := by
  letI : Inhabited G := ⟨Grp.one⟩
  let R := fun t : Item G => ¬ Y t.1.2 ∧ img Z (leftUse L l) t
  let S := fun t : Item G => ¬ X t.1.1 ∧ img Z (rightUse J r) t
  have rr (t) (u : R t) : t.1.2=L := by obtain ⟨_,_,rfl⟩ := u.2; rfl
  have ss (t) (u : S t) : t.1.1=J := by obtain ⟨_,_,rfl⟩ := u.2; rfl
  have lr : ∃ f, Into R (fun t : Nat × G => D t.1 ∧ True) f := by
    by_cases t : Y L
    · exact ⟨fun _ => default,fun i u => (u.1 ((rr i u).symm ▸ t)).elim,
        fun i _ u => (u.1 ((rr i u).symm ▸ t)).elim⟩
    have q := z.size.map (f := leftUse L l) (by
      intro i j a b e
      apply z.left _ _ a b
      exact congrArg (fun v : Item G => (v.1.1,v.2)) e)
    obtain ⟨f,p,g⟩ := q.embed (d.rect (labels G)) (Nat.mul_le_mul_right _ (ua t))
    exact ⟨f,fun _ u => p _ u.2,fun _ _ u v => g _ _ u.2 v.2⟩
  have ls : ∃ f, Into S (fun t : Nat × G => H t.1 ∧ True) f := by
    by_cases t : X J
    · exact ⟨fun _ => default,fun i u => (u.1 ((ss i u).symm ▸ t)).elim,
        fun i _ u => (u.1 ((ss i u).symm ▸ t)).elim⟩
    have q := z.size.map (f := rightUse J r) (by
      intro i j a b e
      apply z.right _ _ a b
      exact congrArg (fun v : Item G => (v.1.2,v.2)) e)
    obtain ⟨f,p,g⟩ := q.embed (h.rect (labels G)) (Nat.mul_le_mul_right _ (ub t))
    exact ⟨f,fun _ u => p _ u.2,fun _ _ u v => g _ _ u.2 v.2⟩
  obtain ⟨f,p,g⟩ := lr
  obtain ⟨f',p',g'⟩ := ls
  let F := fun t : Item G => (true,(t.1.2,(f t).1),(f t).2)
  let T := fun t : Item G => (false,(t.1.1,(f' t).1),(f' t).2)
  let A := fun t => R t ∨ S t
  let B := fun t => @ite _ (R t) (Classical.propDecidable _) (F t) (T t)
  have m : MonoOn A B := by
    apply twoBills (U := R) (V := S) (f := F) (g := T)
    · intro i j u v e; exact g _ _ u v (congrArg (fun z : Slot G => (z.2.1.2,z.2.2)) e)
    · intro i j u v e; exact g' _ _ u v (congrArg (fun z : Slot G => (z.2.1.2,z.2.2)) e)
    intro i j _ _ e; cases (Prod.mk.inj e).1
  obtain ⟨fn,c,u⟩ := core
  apply sumBills u m _ c
  · intro t v
    unfold B; split
    · exact .inr ⟨rfl,rfl,(p _ (by assumption)).1⟩
    exact .inl ⟨rfl,rfl,(p' _ (v.resolve_left (by assumption))).1⟩
  intro i j t v e
  have z' := c i t
  rw [e] at z'
  unfold B at z'
  split at z'
  · have eq : i.1.2 = j.1.2 := ((z'.resolve_left (fun z => by cases z.1)).2.1)
    exact (show R j by assumption).1 (eq ▸ t.1.2)
  have eq : i.1.1 = j.1.1 := ((z'.resolve_right (fun z => by cases z.1)).2.1)
  exact (v.resolve_left (by assumption)).1 (eq ▸ t.1.1)
end Cell
