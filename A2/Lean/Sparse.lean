import Switch

namespace Lift
open Layers

/-- Isolate 1 and 2 in the countable cross. This affects only six cells. -/
def sparse (l j : Nat) : Prop :=
  (l = 0 ∧ (j = 0 ∨ 2 < j)) ∨ (j = 0 ∧ 2 < l) ∨ (l = j ∧ 0 < l ∧ l ≤ 2)

theorem symSparse (l j : Nat) : sparse l j ↔ sparse j l := by
  unfold sparse
  omega

theorem sparseSupport : Grid.Support sparse := by
  have r (l) : ∃ j, sparse l j := by
    by_cases u : 0 < l ∧ l ≤ 2
    · exact ⟨l,.inr (.inr ⟨rfl,u⟩)⟩
    exact ⟨0,by unfold sparse; omega⟩
  refine ⟨fun j => ?_,r⟩
  obtain ⟨l,p⟩ := r j
  exact ⟨l,(symSparse _ _).mp p⟩

theorem sparseNarrow : ¬ Grid.Wide sparse := by
  intro w
  obtain ⟨l,j,hl,hj,p⟩ := w 2
  unfold sparse at p
  omega

theorem sparseDeep (j) : Grid.Deep sparse j ↔ j = 0 := by
  constructor
  · intro h
    obtain ⟨l,hl,p⟩ := h 2
    unfold sparse at p
    omega
  · rintro rfl n
    exact ⟨n+3,by omega,.inr (.inl ⟨rfl,by omega⟩)⟩

theorem sparseRich (l) : Grid.Rich sparse l ↔ l = 0 := by
  constructor
  · intro h
    obtain ⟨j,hj,p⟩ := h 2
    unfold sparse at p
    omega
  · rintro rfl n
    exact ⟨n+3,by omega,.inl ⟨rfl,.inr (by omega)⟩⟩

theorem twoHoles (l) : ∃ u v, u ≠ v ∧ ¬ sparse l u ∧ ¬ sparse l v := by
  by_cases t : l = 0
  · exact ⟨1,2,by unfold sparse; omega⟩
  exact ⟨3,4,by unfold sparse; omega⟩

variable {G : Type} [Grp G] [Numbered G]

theorem sparseImpossible (q : Nat → Nat → G) : ¬ Possible sparse q := by
  rw [possibleIff sparseSupport]
  rintro (w|⟨l,f,h,k⟩|⟨j,_,_,f,h,k⟩)
  · exact sparseNarrow w
  · obtain ⟨u,v,ne,x,y⟩ := twoHoles l
    exact ne (k u v x y (((sparseDeep _).mp (h u x)).trans ((sparseDeep _).mp (h v y)).symm))
  · obtain ⟨u,v,ne,x,y⟩ := twoHoles j
    have a : ¬ sparse u j := fun p => x ((symSparse _ _).mp p)
    have b : ¬ sparse v j := fun p => y ((symSparse _ _).mp p)
    exact ne (k u v (.inl a) (.inl b)
      (((sparseRich _).mp (h u (.inl a))).trans ((sparseRich _).mp (h v (.inl b))).symm))

theorem equalCapacities (q : Nat → Nat → G) :
    Grid.Support sparse ∧ ¬ Grid.Wide sparse ∧ ¬ Grid.Wide (Grid.Cross 1) ∧
    Grid.Deep sparse = Grid.Deep (Grid.Cross 1) ∧
    Grid.Rich sparse = Grid.Rich (Grid.Cross 1) ∧
    (∀ l j, 2 < l ∨ 2 < j → (sparse l j ↔ Grid.Cross 1 l j)) ∧
    Switchable (Grid.Cross 1) q ∧ ¬ Possible sparse q := by
  have h := Grid.crossSupport (k := 1) (by decide +kernel)
  refine ⟨sparseSupport,sparseNarrow,Grid.crossNarrow _,?_,?_,?_,?_,sparseImpossible q⟩
  · funext j
    apply propext
    rw [sparseDeep,Grid.crossDeep]
    omega
  · funext l
    apply propext
    rw [sparseRich]
    constructor
    · rintro rfl n
      exact ⟨n+1,by omega,.inl rfl⟩
    · intro u
      obtain ⟨j,hj,p⟩ := u 1
      exact p.resolve_right (by omega)
  · intro l j e
    unfold sparse Grid.Cross
    omega
  · exact (switchIff h q).mpr ⟨Grid.crossNarrow _,.inl ⟨0,id,
      fun _ t => (t (.inl rfl)).elim,fun _ _ _ _ e => e⟩⟩

end Lift
