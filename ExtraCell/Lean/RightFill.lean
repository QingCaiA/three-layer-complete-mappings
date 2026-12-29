import VerticalBase

namespace Grid
open S

/- A direct injection argument. Start with all unavailable indices and
close under t ↦ 2t+1. Shift precisely this set, fixing the other indices. -/
theorem fillOdds (P : Nat → Prop) (odd : ∀ i, P (2*i+1)) :
    ∃ g : Nat → Nat, Function.Injective g ∧ (∀ i, P (g i)) ∧
      ∀ j, P j → ∃ i, g i = j := by
  classical
  let moved := fun j : Nat =>
    ∀ X : Nat → Prop, (∀ i, ¬ P i → X i) → (∀ i, X i → X (2*i+1)) → X j
  have start : ∀ i, ¬ P i → moved i :=
    fun i h _ initial _ => initial i h
  have step : ∀ i, moved i → moved (2*i+1) :=
    fun i h X initial next => next i (h X initial next)
  have fromPrev (j : Nat) (h : moved j) : ¬ P j ∨ ∃ i, moved i ∧ 2*i+1 = j := by
    refine h (fun k => ¬ P k ∨ ∃ i, moved i ∧ 2*i+1 = k) (fun _ a => .inl a) ?_
    intro k hk
    refine .inr ⟨k,?_,rfl⟩
    rcases hk with a | ⟨i,a,rfl⟩
    · exact start k a
    · exact step i a
  let g := fun i => if moved i then 2*i+1 else i
  refine ⟨g,?_,?_,?_⟩
  · intro i j e
    change (if moved i then 2*i+1 else i) = (if moved j then 2*j+1 else j) at e
    split at e <;> split at e
    · omega
    · rename_i hi hj
      exact False.elim (hj (e ▸ step i hi))
    · rename_i hi hj
      exact False.elim (hi (e.symm ▸ step j hj))
    · exact e
  · intro i
    by_cases hi : moved i
    · rw [show g i = 2*i+1 from ite_eq_left hi]
      exact odd i
    · rw [show g i = i from ite_eq_right hi]
      exact Classical.byContradiction (fun h => hi (start i h))
  · intro j hj
    by_cases u : moved j
    · obtain ⟨i,hi,e⟩ := (fromPrev j u).resolve_left (fun hn => hn hj)
      exact ⟨i,(ite_eq_left hi : g i = 2*i+1).trans e⟩
    · exact ⟨j,ite_eq_right u⟩

/- Complete the partially assigned right permutation independently in
each top suffix (m,n). All odd first coordinates are still available. -/
theorem rightFill (r : Nat → Nat → S)
    (inj : ∀ ⦃i m j n⦄, r i m = r j n → i = j ∧ m = n)
    (shape : ∀ i m, (∃ j, r i m = mid j m) ∨ ∃ u v, r i m = top (2*i) u v)
    (sur : ∀ j m, ∃ i, r i m = mid j m) :
    ∃ R : S → S, Function.Bijective R ∧ (∀ i m, R (mid i m) = r i m) ∧
      (∀ i m n, ∃ t, R (top i m n) = top t m n) ∧
      (∀ i l n, R (bot i l n) = bot i l n) := by
  let free := fun m n t => ∀ i u, r i u ≠ top t m n
  have odds (m n k : Nat) : free m n (2*k+1) := by
    intro i u e
    rcases shape i u with ⟨j,h⟩ | ⟨v,w,h⟩
    · cases h.symm.trans e
    · have h' := (top.inj (h.symm.trans e)).1
      omega
  have noBot (i u k m n : Nat) : r i u ≠ bot k m n := by
    intro e
    rcases shape i u with ⟨j,h⟩ | ⟨v,w,h⟩ <;> cases h.symm.trans e
  let g := fun m n => Classical.choose (fillOdds (free m n) (odds m n))
  have spec (m n : Nat) : Function.Injective (g m n) ∧ (∀ i, free m n (g m n i)) ∧
      ∀ j, free m n j → ∃ i, g m n i = j :=
    Classical.choose_spec (fillOdds (free m n) (odds m n))
  let R : S → S
    | top i m n => top (g m n i) m n
    | mid i m => r i m
    | bot i m n => bot i m n
  refine ⟨R,⟨?_,?_⟩, fun _ _ => rfl, fun i m n => ⟨g m n i,rfl⟩,fun _ _ _ => rfl⟩
  · intro x y e
    cases x with
    | top i m n =>
      cases y with
      | top j u v =>
        obtain ⟨eq,rfl,rfl⟩ := top.inj e
        rw [(spec m n).1 eq]
      | mid j u => exact False.elim ((spec m n).2.1 i j u e.symm)
      | bot j u v => cases e
    | mid i m =>
      cases y with
      | top j u v => exact False.elim ((spec u v).2.1 j i m e)
      | mid j u =>
        obtain ⟨rfl,rfl⟩ := inj e
        rfl
      | bot j u v => exact False.elim (noBot i m j u v e)
    | bot i m n =>
      cases y with
      | top j u v => cases e
      | mid j u => exact False.elim (noBot j u i m n e.symm)
      | bot j u v => exact e
  · intro y
    cases y with
    | top t m n =>
      by_cases used : ∃ i u, r i u = top t m n
      · obtain ⟨i,u,h⟩ := used
        exact ⟨mid i u,h⟩
      · obtain ⟨i,hi⟩ := (spec m n).2.2 t (fun a b e => used ⟨a,b,e⟩)
        exact ⟨top i m n,congrArg (fun j => top j m n) hi⟩
    | mid j m =>
      obtain ⟨i,h⟩ := sur j m
      exact ⟨mid i m,h⟩
    | bot i m n => exact ⟨bot i m n,rfl⟩

end Grid
