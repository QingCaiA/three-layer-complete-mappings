import StrictWeak
import MirrorZero

namespace Bi
open Layers Lift Lift.S Compact.Transpose
open scoped Classical
noncomputable section

variable {G : Type} [Grp G] {P : Nat → Nat → Prop} {q : Nat → Nat → G} {A : Act G}

omit [Grp G] in
private theorem aboveCollapse (x : S G) (i : Nat) (g : G) (m : Nat) :
    Compact.down () x = Compact.F.mid i g m ↔ x = mid i g m := by
  cases x <;> simp [Compact.down]

private theorem downTurn (C : Pairing) (x : S G) :
    Compact.down () (turn C x) = Mirror.turnZero C (Compact.down () x) := by
  cases x <;> rfl

/-- The opposite law holds on all middle outputs even when the two
    bottom outputs need not be equal. -/
theorem transposedMid (C : Pairing) (x y : S G) (i : Nat) (g : G) (m : Nat) :
    prod (Compact.Transpose.flip P) (label q) (Mirror.act C A) (turn C y) (turn C x) =
      mid i g m ↔ prod P q A x y = mid m (Grp.inv g) i := by
  rw [← aboveCollapse,Floor.downMul,downTurn,downTurn,← Mirror.anti,
    ← Floor.downMul,← downTurn,aboveCollapse]
  constructor
  · intro h
    exact (twice C _).symm.trans (congrArg (turn C) h)
  · intro h
    rw [h,turn,invInv]

private theorem rightIsMiddle {f : S G → S G}
    (hp : Function.Injective (fun y => prod P q A (f y) y)) (i : Nat) (g : G) (m : Nat) :
    ∃ j w k, prod P q A (f (mid i g m)) (mid i g m) = mid j w k := by
  have b : prod P q A (f base) base = base := by cases f base <;> rfl
  have ne : prod P q A (f (mid i g m)) (mid i g m) ≠ base := by
    intro h
    cases hp (h.trans b.symm)
  generalize f (mid i g m) = x at ne ⊢
  cases x <;> simp [prod,base] at ne ⊢ <;> simp [ne]

theorem mirrorLoose (C : Compact.Transpose.Pairing) (cm : HasCM (prod P q A)) :
    Loose (prod (Compact.Transpose.flip P) (Compact.Transpose.label q) (Mirror.act C A)) := by
  obtain ⟨f,hf,hp⟩ := Mirror.inverseCM cm
  let k := fun x => turn C (f (turn C x))
  have ti : Function.Injective (turn C (G := G)) :=
    fun {x y} e => (twice C x).symm.trans ((congrArg (turn C) e).trans (twice C y))
  have law (x : S G) (i : Nat) (g : G) (m : Nat) :
      prod (Compact.Transpose.flip P) (label q) (Mirror.act C A) x (k x) = mid i g m ↔
        prod P q A (f (turn C x)) (turn C x) = mid m (Grp.inv g) i := by
    have t := transposedMid (P := P) (q := q) (A := A) C (f (turn C x)) (turn C x) i g m
    rw [twice] at t
    exact t
  refine ⟨k,fun {_ _} h => ti (hf.1 (ti h)),?_,?_,?_⟩
  · intro i g m
    obtain ⟨y,e⟩ := hp.2 (mid m (Grp.inv g) i)
    exact ⟨turn C y,(law _ _ _ _).mpr (by rw [twice]; exact e)⟩
  · intro i g m
    obtain ⟨j,w,l,e⟩ := rightIsMiddle (P := P) (q := q) (A := A) hp.1 m (Grp.inv g) i
    exact ⟨l,Grp.inv w,j,(law _ _ _ _).mpr (by rw [invInv]; exact e)⟩
  · intro i g m x y u v
    exact ti (hp.1 (((law x i g m).mp u).trans ((law y i g m).mp v).symm))

end
end Bi
