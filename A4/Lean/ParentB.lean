import Boundary

namespace Research
open Layers Compact
open Lift (Grp Numbered tag tagInj Compat Lines)

theorem reesSplit {X : Type} {p : X → X → X} {I : X → Prop}
    (h : Cut.Ideal p I) (s : Cut.Small I) :
    HasCM p ↔ HasCM (Cut.inside h) ∧ HasCM (Cut.quotient p I) := Cut.reesIff h s

theorem residual {X : Type} {p : X → X → X}
    (assoc : ∀ x y z, p (p x y) z = p x (p y z)) :
    (HasCM p ↔ HasCM (Cut.quotient p (Cut.core p)) ∧
      ∀ x, Cut.core p x → HasCM (factorOp (ideal p) p x)) ∧
    (HasCM p ↔ ∀ x, Cut.Piece p (Cut.component p x)) :=
  ⟨Cut.coreIff assoc,Cut.components assoc⟩

variable {G B : Type} [Grp G] {P : Nat → Nat → Prop} {a : Nat → Nat}
  {b : Nat → Nat → Nat} {q : Nat → Nat → G} {d : Nat → Nat → Nat → G}

theorem singleZero [Numbered G] (h : Grid.Support P) (c : Compat P a b q d) :
    (∀ x, mul () P a b q d x (.bot ()) = .bot () ∧ mul () P a b q d (.bot ()) x = .bot ()) ∧
    NonInverse (mul () P a b q d) ∧
    (HasCM (mul () P a b q d) ↔ Grid.Wide P ∨ Plus P a ∨ Grid.Extra P b) := by
  letI : Numbered Unit := ⟨1,fun _ => 0,fun {_ _} _ => rfl,fun i => ⟨(),by
    change (0 : Fin 1) = i
    omega⟩⟩
  exact ⟨fun x => by cases x <;> exact ⟨rfl,rfl⟩,nonInverse () P a b q d,finite () h c⟩

variable (o : B) [Numbered B]

theorem finiteBottom [Numbered G] (rows : ∀ l, ∃ j, P l j) (cols : ∀ j, ∃ l, P l j)
    (link : ∀ m n t, P (b m n) (a t))
    (transport : ∀ t m n s u v, d t m n * q (b m n) (a s) * d s u v = d t u v) :
    Denumerable (F G B) ∧ Regular (mul o P a b q d) ∧ NonInverse (mul o P a b q d) ∧
    (∀ x y z, mul o P a b q d (mul o P a b q d x y) z = mul o P a b q d x (mul o P a b q d y z)) ∧
    Graded (mul o P a b q d) rank ∧ Lines (mul o P a b q d) rank row col ∧
    ((∃ f : F G B → F G B, Function.Bijective f ∧
        Function.Bijective (fun x => mul o P a b q d x (f x))) ↔
      (∀ n, ∃ l j, n < l ∧ n < j ∧ P l j) ∨
      (∃ u : Nat → Nat, (∀ i, ((¬ ∃ t, a t = i) ∨ i = a 0) → ∀ n, ∃ l, n < l ∧ P l (u i)) ∧
        ∀ i j, ((¬ ∃ t, a t = i) ∨ i = a 0) → ((¬ ∃ t, a t = j) ∨ j = a 0) →
          u i = u j → i = j) ∨
      (∃ v : Nat → Nat, (∀ m, ((∀ s t, b s t ≠ m) ∨ m = b 0 0) →
        ∀ n, ∃ j, n < j ∧ P (v m) j) ∧
        ∀ m n, ((∀ s t, b s t ≠ m) ∨ m = b 0 0) →
          ((∀ s t, b s t ≠ n) ∨ n = b 0 0) → v m = v n → m = n)) := by
  have h : Grid.Support P := ⟨cols,rows⟩
  have c : Compat P a b q d := ⟨link,transport⟩
  exact ⟨denumerable ⟨tag,tagInj⟩,regular o a b q d h,nonInverse o P a b q d,assoc o c,
    graded o h c,coordinates o h c,finite o h c⟩

theorem fromRawData [Numbered G] (P : Nat → Nat → Prop) (a : Nat → Nat)
    (b : Nat → Nat → Nat) (q : Nat → Nat → G) :
    (∃ d, Regular (mul o P a b q d) ∧
      (∀ x y z, mul o P a b q d (mul o P a b q d x y) z =
        mul o P a b q d x (mul o P a b q d y z)) ∧ HasCM (mul o P a b q d)) ↔
    Grid.Support P ∧ Grid.Linked P a b ∧
    (∃ r s : Nat → G, ∀ m n i, q (b m n) (a i) = r (b m n) * s (a i)) ∧
    (Grid.Wide P ∨ Plus P a ∨ Grid.Extra P b) := by
  constructor
  · rintro ⟨d,r,t,u⟩
    have h := (regularIff o).mp r
    have c := (assocIff o h).mp t
    exact ⟨h,c.linked,Lift.flatIff.mp (Lift.compatIff.mp c).2.1,(finite o h c).mp u⟩
  · rintro ⟨h,l,f,t⟩
    obtain ⟨d,c⟩ := (Lift.admitsIff (q := q)).mpr ⟨l,Lift.flatIff.mpr f⟩
    exact ⟨d,regular o a b q d h,assoc o c,(finite o h c).mpr t⟩

theorem twoThresholds [Numbered G] (k m : Nat) (hk : 0 < k) (q : Nat → Nat → G) :
    (HasCM (cross o k m q) ↔ m+1 ≤ k) ∧ (HasCM (dual o k m q) ↔ m+1 ≤ k) :=
  thresholds o k m hk q

theorem criticalLoss [Numbered G] (h : Grid.Support P) (c : Compat P a b q d) :
    HasCM (Lift.op P a b q d) ∧ ¬ HasCM (mul o P a b q d) ↔
    ¬ Grid.Wide P ∧ (∃ u : Subtype (Grid.Miss a) → Subtype (Grid.Deep P), Function.Bijective u) :=
  Flip.critical o h c

theorem bitWitness :
    ¬ HasCM (fun x y : Bool => x * y) ∧ HasCM (cross o 2 1 Lift.twist) ∧
    ¬ HasCM (cross o 2 2 Lift.twist) ∧ HasCM (Lift.crossOp 2 2 Lift.twist) := by
  obtain ⟨_,_,a,b,_,_,c⟩ := twins o 2 (by decide +kernel) Lift.twist
  exact ⟨Lift.noBit,a,b,c⟩

omit [Numbered B] in
theorem layerwise (h : Grid.Support P) (c : Compat P a b q d)
    (cnt : ∃ num : G → Nat, Function.Injective num)
    (caseG : Grid.Wide P ∨ ∃ u : Nat → G, Function.Injective u) :
    ∃ f : F G B → F G B, Function.Bijective f ∧
      Function.Bijective (fun x => mul o P a b q d x (f x)) ∧
      (∀ i m n, f (.top i m n) = .top i m n) ∧ ∀ r, f (.bot r) = .bot r := by
  rcases caseG with w|u
  · exact wideFixed o h c w cnt
  · exact unlimited o h ⟨cnt,u⟩

end Research
