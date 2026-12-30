import Obstacle
open Finset Function SumFive
namespace Repair
noncomputable section
set_option maxHeartbeats 1200000

theorem oldDifferent {F : M → M} {X : M} {i : Fin 16} (s : X+F X=wanted i) :
    F X ≠ f X := by
  intro e
  rw [e] at s
  have h := oldLabel X
  unfold plus at h
  rw [s,(fresh i).1] at h
  contradiction

theorem hit {F : M → M} (a : Injective F) (b : Injective (fun x => x * F x))
    {X U V : M} {i : Fin 16} (s : X+F X=wanted i)
    (u : f U=F X) (v : p0 V=X*F X) :
    X ∈ outside F ∨ U ∈ outside F ∨ V ∈ outside F := by
  have dx := oldDifferent s
  have du : F U ≠ f U := by
    intro e
    have h := a (e.trans u)
    exact dx (h ▸ e)
  have dv : F V ≠ f V := by
    intro e
    have h : V=X := b (by change V*F V=X*F X; rw [e]; exact v)
    exact dx (h ▸ e)
  have ext (t) (d : F t ≠ f t) (n : ¬ t ∈ outside F) : t ∈ inside := by
    by_contra h
    exact n (mem_filter.mpr ⟨mem_univ _,h,d⟩)
  by_contra z
  exact blocked (ext X dx fun h => z (.inl h)) (ext U du fun h => z (.inr (.inl h)))
    (ext V dv fun h => z (.inr (.inr h)))
    (by rw [u]; exact v.symm) i (by rw [u]; exact s)

theorem fixed {F : M → M} (a : Injective F) (b : Injective (fun x => x * F x))
    (h : ∀ x, x ∉ inside → F x = f x) (i : Fin 16) (x : M) : x+F x ≠ wanted i := by
  intro s
  obtain ⟨u,r⟩ := witness.1.2 (F x)
  obtain ⟨v,t⟩ := witness.2.2 (x*F x)
  have no (j) (p : j ∈ outside F) : False :=
    (mem_filter.mp p).2.2 (h _ (mem_filter.mp p).2.1)
  exact (hit a b s r t).elim (no _) (fun z => z.elim (no _) (no _))

theorem six {F : M → M} (a : Injective F) (b : Injective (fun x => x * F x))
    (h : ∀ i, ∃ x, x + F x = wanted i) : 6 ≤ (outside F).card := by
  choose x s using h
  have dx : Injective x := by
    intro i j e
    apply distinct
    rw [← s i,← s j,e]
  choose u r using fun i => witness.1.2 (F (x i))
  choose v t using fun i => witness.2.2 (x i * F (x i))
  have du : Injective u := by
    intro i j e
    apply dx; apply a; rw [← r i,← r j,e]
  have dv : Injective v := by
    intro i j e
    apply dx; apply b
    change x i*F (x i) = x j*F (x j)
    rw [← t i,← t j,e]
  have bill := Joint.three (outside F) x u v dx du dv
    (fun i => hit a b (s i) (r i) (t i))
  rw [Fintype.card_fin] at bill
  omega

theorem lower (F : Matrix (Fin 2) (Fin 2) (ZMod 5) → Matrix (Fin 2) (Fin 2) (ZMod 5))
    (a : Bijective F) (b : Bijective (fun x => x * F x)) (c : Bijective (fun x => x + F x)) :
    inside.card=56 ∧ 6 ≤ ((univ : Finset M).filter fun x => x ∉ inside ∧ F x ≠ f x).card :=
  ⟨size,six a.1 b.1 (fun i => c.2 (wanted i))⟩

#print axioms lower
#print axioms fixed
end
end Repair
