import Switch

namespace Lift
open Layers
open scoped Classical

instance bitGroup : Grp Bool where
  mul := Bool.xor
  one := false
  inv := id
  assoc := by decide +kernel
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  inv_mul := by decide +kernel
  mul_inv := by decide +kernel

instance bitNumber : Numbered Bool where
  size := 2
  index := fun x => if x then 1 else 0
  bij := by
    constructor
    · intro x y
      cases x <;> cases y <;> decide +kernel
    · intro i
      by_cases e : i = 0
      · exact ⟨false,e.symm⟩
      exact ⟨true,by change (1 : Fin 2) = i; omega⟩

theorem noBit : ¬ HasCM (fun x y : Bool => x * y) := by
  rintro ⟨f,h,t⟩
  have n := h.1.ne (show false ≠ true by decide +kernel)
  have m := t.1.ne (show false ≠ true by decide +kernel)
  change false * f false ≠ true * f true at m
  generalize f false = x at n m
  generalize f true = y at n m
  cases x <;> cases y <;> first | exact n rfl | exact m rfl

def twist (l j : Nat) := decide (l = 1 ∧ j = 1)
def unitBit (_ _ : Nat) := false
def double (u _v : Nat) : Nat := u % 2

/-- A fully supported 2 by 2 rectangle inside the first two rows.
    Changing a single supported label destroys this projection. -/
theorem twistObstruction :
    Grid.Linked (Grid.dual 2) id double ∧
    (∃ d, Compat (Grid.dual 2) id double unitBit d ∧
      HasCM (op (Grid.dual 2) id double unitBit d)) ∧
    (¬ ∃ d, Compat (Grid.dual 2) id double twist d) ∧
    (∃ d, Compat (Grid.dual 2) id Grid.fixed twist d ∧
      HasCM (op (Grid.dual 2) id Grid.fixed twist d)) := by
  have h := Grid.dualSupport (k := 2) (by decide +kernel)
  have link : Grid.Linked (Grid.dual 2) id double := fun m _ _ =>
    .inr (Nat.mod_lt m (by decide +kernel))
  have fit : Grid.Fits (Grid.dual 2) id :=
    ⟨id,fun i mi => (mi ⟨i,rfl⟩).elim,fun _ _ _ _ e => e⟩
  have u : Compat (Grid.dual 2) id double unitBit (canonical id double unitBit) :=
    compatIff.mpr ⟨link,fun _ _ _ _ _ _ => rfl,rfl⟩
  have s : Compat (Grid.dual 2) id Grid.fixed twist (canonical id Grid.fixed twist) :=
    compatIff.mpr ⟨fun _ _ _ => .inr (show 0 < 2 by decide +kernel),
      flatOfSingleton twist (.inr ⟨0,fun _ _ => rfl⟩),rfl⟩
  refine ⟨link,⟨_,u,(classification h u).mpr (.inr (.inl fit))⟩,?_,
    ⟨_,s,(classification h s).mpr (.inr (.inl fit))⟩⟩
  intro k
  have v := (admitsIff.mp k).2 0 1 0 1 0 0
  exact Bool.noConfusion (show true = false from v)

/-- The group labels are not globally separable even on the support. -/
theorem genuineTwist :
    ¬ ∃ r s : Nat → Bool, ∀ l j, Grid.Cross 2 l j → twist l j = r l * s j := by
  rintro ⟨r,s,h⟩
  have sub (i m n) : Grid.Cross 2 (double m n) (double i 0) :=
    .inr (Nat.mod_lt i (by decide +kernel))
  have f : Flat (fun i => double i 0) double twist :=
    flatIff.mpr ⟨r,s,fun m n i => h _ _ (sub i m n)⟩
  exact Bool.noConfusion (show true = false from f 0 1 0 1 0 0)

theorem twistedTwins :
    ¬ HasCM (fun x y : Bool => x * y) ∧
    SameData (crossOp 2 2 twist) (crossOp 2 3 twist) rank ∧
    HasCM (crossOp 2 2 twist) ∧ ¬ HasCM (crossOp 2 3 twist) :=
  ⟨noBit,sharpTwins 2 (by decide +kernel) twist⟩

end Lift
