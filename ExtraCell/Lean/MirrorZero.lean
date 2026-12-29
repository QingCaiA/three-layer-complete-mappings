import Mirror
import Floor

namespace Bi.Mirror
open Layers Lift Compact.Transpose Compact.F
open scoped Classical
noncomputable section

variable (C : Pairing) {G : Type} [Grp G] {P : Nat → Nat → Prop}
    {q : Nat → Nat → G} {A : Act G}

def turnZero : Compact.F G Unit → Compact.F G Unit
  | top i m n => top (C.pack (m,n)) (C.unpack i).1 (C.unpack i).2
  | mid i x l => mid l (Grp.inv x) i
  | bot _ => bot ()

theorem undo (x : Compact.F G Unit) : turnZero C (turnZero C x) = x := by
  cases x with
  | top i m n => simp only [turnZero,C.encode,C.decode]
  | mid i x l => rw [turnZero,turnZero,invInv]
  | bot _ => rfl

/-- On the singleton bottom this is an anti-isomorphism on all pairs. -/
theorem anti (x y : Compact.F G Unit) :
    turnZero C (Floor.mul () P q A x y) =
    Floor.mul () (Compact.Transpose.flip P) (label q) (act C A) (turnZero C y) (turnZero C x) := by
  cases x with
  | bot _ => cases y <;> rfl
  | top i m n =>
    cases y with
    | bot _ => rfl
    | top _ _ _ => rfl
    | mid j y k =>
      by_cases h : A.dom (i,m,n) j <;>
        simp [Floor.mul,turnZero,act,swapT,C.encode,C.decode,h,invMul]
  | mid i x l =>
    cases y with
    | bot _ => rfl
    | top t m n =>
      by_cases h : A.ran (t,m,n) l <;>
        simp [Floor.mul,turnZero,act,swapT,C.encode,C.decode,h,invMul]
    | mid j y k =>
      by_cases h : P l j <;>
        simp [Floor.mul,turnZero,Compact.Transpose.flip,label,h,invTriple]

theorem zeroCM :
    HasCM (Floor.mul () P q A) ↔
    HasCM (Floor.mul () (Compact.Transpose.flip P) (label q) (act C A)) :=
  antiIff (turnZero C) (undo C) (anti C)

theorem duality :
    Compact.Tight (prod P q A) ↔
    Compact.Tight (prod (Compact.Transpose.flip P) (label q) (act C A)) :=
  (Floor.bridge ()).symm.trans ((zeroCM C).trans (Floor.bridge ()))

theorem finiteCM {B B' : Type} [Numbered B] [Numbered B'] (o : B) (o' : B') :
    HasCM (Floor.mul o P q A) ↔
    HasCM (Floor.mul o' (Compact.Transpose.flip P) (label q) (act C A)) :=
  (Floor.single o).trans ((zeroCM C).trans (Floor.single o').symm)

end
end Bi.Mirror
