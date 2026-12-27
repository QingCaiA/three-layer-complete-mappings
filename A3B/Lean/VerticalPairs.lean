import VerticalBase
import Assembly

namespace Grid
open Layers S
open scoped Classical
noncomputable section

variable {P : Nat → Nat → Prop} {a : Nat → Nat} {b : Nat → Nat → Nat} {E : Route.Graph}

theorem cofinalImage (hb : ¬ Omits b) :
    ∃ d, ∀ m, d < m → ∃ u v, b u v = m := by
  apply Classical.byContradiction
  intro no
  apply hb
  intro d
  apply Classical.byContradiction
  intro h
  refine no ⟨d,fun m hm => ?_⟩
  apply Classical.byContradiction
  intro z
  exact h ⟨m,hm,fun u v e => z ⟨u,v,e⟩⟩

/-- Finitely many labels are used at any fixed i. All but at most one
have their output suffix in a fixed finite prefix. -/
theorem labelBound (hb : ¬ Omits b) (g : Vertical P b E) (i : Nat) :
    ∃ d, ∀ m j l, E i m j l → l ≤ d := by
  obtain ⟨d,h⟩ := cofinalImage hb
  have one (m : Nat) : ∃ u, ∀ j l, E i m j l → l ≤ u := by
    by_cases t : ∃ j l, E i m j l
    · obtain ⟨j,l,e⟩ := t
      exact ⟨l,fun k v y => Nat.le_of_eq (g.2.1 _ _ _ _ _ _ y e).2⟩
    · exact ⟨0,fun j l e => False.elim (t ⟨j,l,e⟩)⟩
  obtain ⟨z,bd⟩ := finiteBound (fun m => (one m).choose) d
  have u (m) (t : d < m) : ¬ Gap b m := by
    obtain ⟨x,y,e⟩ := h m t
    exact fun k => k x y e
  by_cases k : ∃ m j l, d < m ∧ E i m j l
  · obtain ⟨m,j,l,t,e⟩ := k
    refine ⟨max z l,fun n r s p => ?_⟩
    by_cases w : n ≤ d
    · exact Nat.le_trans (Nat.le_trans ((one n).choose_spec r s p) (bd _ w)) (Nat.le_max_left _ _)
    · have en := g.2.2.2.2.1 i n r s m j l p e (u _ (by omega)) (u _ t)
      subst n
      have := (g.2.1 _ _ _ _ _ _ p e).2
      omega
  · refine ⟨z,fun m j l e => ?_⟩
    have w : m ≤ d := Nat.le_of_not_lt fun t => k ⟨m,j,l,t,e⟩
    exact Nat.le_trans ((one m).choose_spec j l e) (bd _ w)

/-- If a product lacks a middle column, its suffix occurs in b. Give
it a distinct high left label and a reserved even top column. -/
theorem middleChoices (hb : ¬ Omits b) (g : Vertical P b E) :
    ∃ d : Nat → Nat, (∀ i m j l, E i m j l → l ≤ d i) ∧
      (∀ i l, d i < l → ∃ u v, b u v = l) ∧
      ∃ f : Nat → Nat → Nat × S, ∀ i m,
      (∃ j l, E i m j l ∧ f i m = (l,mid j m)) ∨
      ((¬ ∃ j l, E i m j l) ∧ ∃ u v, b u v = m ∧ f i m = (d i + m + 1,top (2*i) u v)) := by
  obtain ⟨r,hr⟩ := cofinalImage hb
  let d := fun i => max r (labelBound hb g i).choose
  refine ⟨d,fun i m j l p => Nat.le_trans ((labelBound hb g i).choose_spec m j l p)
    (Nat.le_max_right _ _), fun i l e => hr l (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) e),?_⟩
  have ex (i m) : ∃ p : Nat × S,
      (∃ j l, E i m j l ∧ p = (l,mid j m)) ∨
      ((¬ ∃ j l, E i m j l) ∧ ∃ u v, b u v = m ∧ p = (d i + m + 1,top (2*i) u v)) := by
    by_cases k : ∃ j l, E i m j l
    · obtain ⟨j,l,e⟩ := k
      exact ⟨_,.inl ⟨j,l,e,rfl⟩⟩
    · have w : ∃ u v, b u v = m := by
        apply Classical.byContradiction
        intro z
        exact k (g.2.2.2.2.2.1 i m (fun u v q => z ⟨u,v,q⟩))
      obtain ⟨u,v,e⟩ := w
      exact ⟨_,.inr ⟨k,u,v,e,rfl⟩⟩
  exact ⟨fun i m => (ex i m).choose,fun i m => (ex i m).choose_spec⟩

def GoodPair (P : Nat → Nat → Prop) (a : Nat → Nat) (b : Nat → Nat → Nat)
    (l : Nat → Nat → Nat) (r : Nat → Nat → S) : Prop :=
  (∀ i, Function.Injective (l i)) ∧
  (∀ ⦃i m j n⦄, r i m = r j n → i = j ∧ m = n) ∧
  (∀ i m, (∃ j, r i m = mid j m) ∨ ∃ u v, r i m = top (2*i) u v) ∧
  (∀ j m, ∃ i, r i m = mid j m) ∧
  (∀ i m, op P a b (mid i (l i m)) (r i m) = mid i m)

theorem makePairs (c : Linked P a b) (hb : ¬ Omits b) (g : Vertical P b E) :
    ∃ l r, GoodPair P a b l r := by
  obtain ⟨d,bd,hi,f,hs⟩ := middleChoices hb g
  refine ⟨fun i m => (f i m).1,fun i m => (f i m).2,?_,?_,?_,?_,?_⟩
  · intro i m n eq
    rcases hs i m with ⟨j,l,p,e⟩ | ⟨_,u,v,_,e⟩ <;>
      rcases hs i n with ⟨k,s,q,w⟩ | ⟨_,x,y,_,w⟩ <;> simp only [e,w] at eq
    · subst s
      exact g.2.2.2.1 i m j l n k p q
    · have := bd i m j l p
      omega
    · have := bd i n k s q
      omega
    · omega
  · intro i m j n eq
    rcases hs i m with ⟨t,l,p,e⟩ | ⟨_,u,v,h,e⟩ <;>
      rcases hs j n with ⟨k,s,q,w⟩ | ⟨_,x,y,z,w⟩ <;> simp [e,w] at eq
    · obtain ⟨rfl,rfl⟩ := eq
      exact ⟨g.2.2.1 _ _ _ _ _ _ p q,rfl⟩
    · grind
  · intro i m
    rcases hs i m with ⟨j,l,p,e⟩ | ⟨_,u,v,_,e⟩
    · exact .inl ⟨j,by simp [e]⟩
    · exact .inr ⟨u,v,by simp [e]⟩
  · intro j m
    obtain ⟨i,l,p⟩ := g.2.2.2.2.2.2 j m
    refine ⟨i,?_⟩
    rcases hs i m with ⟨k,s,q,e⟩ | ⟨bad,_⟩
    · simp [e,(g.2.1 _ _ _ _ _ _ q p).1]
    · exact False.elim (bad ⟨j,l,p⟩)
  · intro i m
    rcases hs i m with ⟨j,l,p,e⟩ | ⟨_,u,v,h,e⟩
    · simp [e,op,g.1 _ _ _ _ p]
    · obtain ⟨s,t,k⟩ := hi i (d i + m + 1) (by omega)
      have p := c s t (2*i)
      rw [k] at p
      simp [e,op,p,h]

end
end Grid
