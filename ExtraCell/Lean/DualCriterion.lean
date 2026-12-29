import Duality

namespace Compact
open Layers Lift Transpose

variable {G : Type} [Grp G] [Numbered G] {P : Nat → Nat → Prop} {a : Nat → Nat}
  {b : Nat → Nat → Nat} {q : Nat → Nat → G} {d : Nat → Nat → Nat → G}

omit [Grp G] [Numbered G] in
theorem forgetBottom {p : S G → S G → S G} (t : Tight p) : HasCM p := by
  obtain ⟨f,h,k,_⟩ := t
  exact ⟨f,h,k⟩

theorem missesBounded (nw : ¬ Grid.Wide P) (fit : Grid.Fits P a) :
    ∃ n, ∀ i, Grid.Miss a i → i ≤ n := by
  obtain ⟨_,k,_,small⟩ := Grid.narrow nw
  obtain ⟨f,bij,w⟩ := (Grid.capacityIff.mpr (.inr fit)).resolve_left nw
  exact Grid.finiteSlots k _ (fun _ => ⟨f,bij.1,fun i _ t => small _ (w i t)⟩)

/-- The weaker horizontal bound first forces bounded omissions. On the
transposed table this enables the stronger vertical bound. -/
theorem necessary (c : Grid.Linked P a b) (cm : Tight (op P a b q d)) :
    Grid.Wide P ∨ Plus P a ∨ Grid.Extra P b := by
  by_cases nw : Grid.Wide P
  · exact .inl nw
  rcases (Lift.necessary c (forgetBottom cm)).resolve_left nw with fit | e
  · obtain ⟨C⟩ := pairing
    obtain ⟨n,bd⟩ := missesBounded nw fit
    have few : ¬ Grid.Omits (last C a) := by
      intro om
      obtain ⟨i,hi,t⟩ := om n
      exact Nat.not_lt_of_ge (bd _ ((omitted C i).mp t)) hi
    have dc := (duality C).mp cm
    exact .inr (.inl ((extra C).mp (Count.vertical (Grid.transposeNarrow nw) few
      (linked C c) (forgetBottom dc))))
  · exact .inr (.inr e)

theorem byHorizontal
    (hor : ∀ {P a b} {q : Nat → Nat → G} {d : Nat → Nat → Nat → G},
      Grid.Support P → Compat P a b q d → (Grid.Wide P ∨ Plus P a) → Tight (op P a b q d))
    (h : Grid.Support P) (c : Compat P a b q d) :
    Tight (op P a b q d) ↔ Grid.Wide P ∨ Plus P a ∨ Grid.Extra P b := by
  refine ⟨necessary c.linked,?_⟩
  rintro (w|u|v)
  · exact hor h c (.inl w)
  · exact hor h c (.inr u)
  · obtain ⟨C⟩ := pairing
    exact (duality C).mpr (hor (supports h) (compatible C c) (.inr ((plus C).mpr v)))

theorem crossPlus (k m : Nat) :
    Plus (Grid.Cross k) (Grid.shift m) ↔ m + 1 ≤ k := by
  have t (i) : (Grid.Miss (Grid.shift m) i ∨ i = Grid.shift m 0) ↔ i < m+1 := by
    rw [Grid.shiftMiss,Grid.shift]
    omega
  constructor
  · rintro ⟨f,l,r⟩
    exact Grid.sizeBound _ _ f
      (fun i u => (Grid.crossDeep k _).mp (l _ ((t i).mpr u)))
      (fun i j u v => r i j ((t i).mpr u) ((t j).mpr v))
  · intro h
    exact ⟨id,fun i u => (Grid.crossDeep k _).mpr
      (Nat.lt_of_lt_of_le ((t i).mp u) h),fun _ _ _ _ e => e⟩

theorem crossCondition (k m : Nat) :
    Grid.Wide (Grid.Cross k) ∨ Plus (Grid.Cross k) (Grid.shift m) ∨
      Grid.Extra (Grid.Cross k) Grid.fixed ↔ m+1 ≤ k := by
  have nw := Grid.crossNarrow k
  constructor
  · intro u
    exact (crossPlus k m).mp ((u.resolve_left nw).resolve_right
      (fun e => Grid.fewGaps nw e Grid.fixedOmits))
  · exact fun h => .inr (.inl ((crossPlus k m).mpr h))

theorem dualCondition (k m : Nat) :
    Grid.Wide (Grid.dual k) ∨ Plus (Grid.dual k) Grid.constant ∨
      Grid.Extra (Grid.dual k) (Grid.tailMap m) ↔ m+1 ≤ k := by
  have nw : ¬ Grid.Wide (Grid.dual k) := Grid.transposeNarrow (Grid.crossNarrow k)
  have no : ¬ Plus (Grid.dual k) Grid.constant := by
    rintro ⟨f,l,r⟩
    exact Grid.dualNoFit k ⟨f,fun i t => l i (.inl t),
      fun i j u v => r i j (.inl u) (.inl v)⟩
  constructor
  · intro t
    obtain ⟨f,h,u⟩ := (t.resolve_left nw).resolve_left no
    exact Grid.sizeBound _ _ f (fun i e => (Grid.crossDeep k _).mp (h i ((Grid.tailKey m i).mpr e)))
      (fun i j p q => u i j ((Grid.tailKey m i).mpr p) ((Grid.tailKey m j).mpr q))
  · intro le
    exact .inr (.inr ⟨id,fun i e =>
      (Grid.crossDeep k i).mpr (Nat.lt_of_lt_of_le ((Grid.tailKey m i).mp e) le),fun _ _ _ _ eq => eq⟩)

end Compact
