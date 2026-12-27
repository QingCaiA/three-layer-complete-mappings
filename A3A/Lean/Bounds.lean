import Orbit
namespace Bi
open Lift Lift.Count Layers

variable {G : Type} {P : Nat → Nat → Prop} {A : Act G}

theorem uniformBound {X Y : Nat → Prop} (b : ∃ k, ∀ j, Y j → j ≤ k)
    (f : ∀ n : Nat, FitsIn (fun i => i ≤ n ∧ X i) Y) :
    ∃ k, ∀ i, X i → i ≤ k := by
  obtain ⟨k,h⟩ := b
  apply Grid.finiteSlots (k+1)
  intro n
  obtain ⟨g,u,v⟩ := f n
  obtain ⟨π,p,e⟩ := Grid.extendPrefix _ g v (n+1)
  refine ⟨π,p.1,fun i t hi => ?_⟩
  rw [e i (by omega) ⟨t,hi⟩]
  exact Nat.lt_succ_of_le (h _ (u _ ⟨t,hi⟩))

theorem boundedMiss (nw : ¬ Grid.Wide P) (h : Hall P A) : ∃ k, ∀ i, (¬ Hit A i) → i ≤ k := by
  obtain ⟨_,k,_,b⟩ := Grid.narrow nw
  apply uniformBound (Y := Grid.Deep P) ⟨k,fun j d => Nat.le_of_lt (b j d)⟩
  intro n
  obtain ⟨f,u,v⟩ := h (fun i => i ≤ n ∧ ¬ Hit A i) ⟨n,fun _ t => t.1⟩
  refine ⟨f,?_,v⟩
  intro i t
  rcases u i t with d|⟨j,hj,r⟩
  · exact d
  · exact (hj.2 (reaches r)).elim

end Bi
