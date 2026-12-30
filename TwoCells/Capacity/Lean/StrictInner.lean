import Algebra
import Strict
import TightClassification

namespace Bi
open Lift Layers

variable {P : Nat → Nat → Prop}

theorem rowsBound (h : Grid.Support P) (nw : ¬ Grid.Wide P) :
    ∃ n, ∀ l, ∃ j, j ≤ n ∧ P l j := by
  obtain ⟨b,k,deep,small⟩ := Grid.narrow nw
  obtain ⟨s,bd⟩ := Grid.finiteBound (fun l => (h.rows l).choose) b
  refine ⟨max s k,fun l => ⟨_,?_,(h.rows l).choose_spec⟩⟩
  by_cases u : l ≤ b
  · exact Nat.le_trans (bd _ u) (Nat.le_max_left _ _)
  have v := deep l _ (Nat.lt_of_not_ge u) (h.rows l).choose_spec
  exact Nat.le_trans (Nat.le_of_lt (small _ v)) (Nat.le_max_right _ _)

namespace Inner

variable {G : Type} [Grp G] {a : Nat → Nat} {b : Nat → Nat → Nat}
  {q : Nat → Nat → G} {d : Nat → Nat → Nat → G}

def act (P : Nat → Nat → Prop) (a : Nat → Nat) (b : Nat → Nat → Nat)
    (q : Nat → Nat → G) (d : Nat → Nat → Nat → G) : Act G where
  dom t j := P (b t.2.1 t.2.2) j
  a t _ := a t.1
  u t j := d t.1 t.2.1 t.2.2 * q (b t.2.1 t.2.2) j
  ran t l := P l (a t.1)
  b t _ := b t.2.1 t.2.2
  v t l := q l (a t.1) * d t.1 t.2.1 t.2.2

theorem law (c : Compat P a b q d) : Law P q (act P a b q d) where
  ld _ _ _ := ⟨fun t => ⟨t,c.linked _ _ _⟩,fun t => t.1⟩
  rd _ _ _ := ⟨fun t => ⟨t,c.linked _ _ _⟩,fun t => t.1⟩
  left t s j _ := by
    refine ⟨rfl,?_⟩
    simp only [act,mulT]
    rw [← Grp.assoc _ (d s.1 s.2.1 s.2.2),c.rect]
  right t s l _ := by
    refine ⟨rfl,?_⟩
    simp only [act,mulT]
    rw [Grp.assoc (q l (a t.1)),← Grp.assoc (d t.1 t.2.1 t.2.2),c.rect]
  link _ _ _ := and_comm
  label _ _ _ _ _ := (Grp.assoc _ _ _).symm

theorem product : prod P q (act P a b q d) = Lift.op P a b q d := by
  funext x y
  cases x <;> cases y <;> first | rfl | (simp only [act,prod,Lift.op,Grp.assoc] <;> rfl)

theorem gaps (c : Grid.Linked P a b) : Gaps (act P a b q d) ↔ Grid.Omits b := by
  constructor
  · intro h n
    obtain ⟨m,gt,p⟩ := h n
    exact ⟨m,gt,fun u v => p (0,u,v) (b 0 0) (c 0 0 0)⟩
  intro h n
  obtain ⟨m,gt,p⟩ := h n
  exact ⟨m,gt,fun t _ _ => p t.2.1 t.2.2⟩

theorem miss (c : Grid.Linked P a b) (i : Nat) :
    ¬ Hit (act P a b q d) i ↔ Grid.Miss a i := by
  constructor
  · rintro h ⟨t,p⟩
    exact h ⟨(t,0,0),a 0,c 0 0 0,p⟩
  rintro h ⟨t,_,_,e⟩
  exact h ⟨t.1,e⟩

theorem tight [Numbered G] (h : Grid.Support P) (c : Compat P a b q d) :
    Compact.Tight (prod P q (act P a b q d)) ↔
      Grid.Wide P ∨ Compact.Plus P a ∨ Grid.Extra P b := by
  rw [product]
  exact Compact.classification h c

end Inner
end Bi
