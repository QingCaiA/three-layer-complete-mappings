import Examples
import Sparse

/- Main entry points. Neither the group nor its sandwich labels are
   assumed commutative. The existence statements use one function on S G. -/
namespace Research
open Layers Lift

variable {G : Type} [Grp G] {P : Nat → Nat → Prop} {a : Nat → Nat}
  {b : Nat → Nat → Nat} {q : Nat → Nat → G} {d : Nat → Nat → Nat → G}

theorem finiteLocalGroup [Numbered G] (rows : ∀ l, ∃ j, P l j) (cols : ∀ j, ∃ l, P l j)
    (link : ∀ m n t, P (b m n) (a t))
    (transport : ∀ t m n s u v, d t m n * q (b m n) (a s) * d s u v = d t u v) :
    Denumerable (S G) ∧ Regular (op P a b q d) ∧ NonInverse (op P a b q d) ∧
    (∀ x y z, op P a b q d (op P a b q d x y) z = op P a b q d x (op P a b q d y z)) ∧
    Graded (op P a b q d) rank ∧ Lines (op P a b q d) rank row col ∧
    ((∃ f : S G → S G, Function.Bijective f ∧
        Function.Bijective (fun x => op P a b q d x (f x))) ↔
      (∀ n, ∃ l j, n < l ∧ n < j ∧ P l j) ∨
      (∃ u : Nat → Nat, (∀ i, (¬ ∃ t, a t = i) → ∀ n, ∃ l, n < l ∧ P l (u i)) ∧
        ∀ i j, (¬ ∃ t, a t = i) → (¬ ∃ t, a t = j) → u i = u j → i = j) ∨
      (∃ v : Nat → Nat, (∀ m, ((∀ s t, b s t ≠ m) ∨ m = b 0 0) →
        ∀ n, ∃ j, n < j ∧ P (v m) j) ∧
        ∀ m n, ((∀ s t, b s t ≠ m) ∨ m = b 0 0) →
          ((∀ s t, b s t ≠ n) ∨ n = b 0 0) → v m = v n → m = n)) := by
  have h : Grid.Support P := ⟨cols,rows⟩
  have c : Compat P a b q d := ⟨link,transport⟩
  exact ⟨denumerable ⟨tag,tagInj⟩,regular a b q d h,nonInverse P a b q d,assoc c,
    graded h c,coordinates h c,classification h c⟩

/-- No compatibility, regularity or support hypotheses in this equivalence. -/
theorem fromRawData [Numbered G] (P : Nat → Nat → Prop) (a : Nat → Nat)
    (b : Nat → Nat → Nat) (q : Nat → Nat → G) :
    (∃ d, Regular (op P a b q d) ∧
      (∀ x y z, op P a b q d (op P a b q d x y) z = op P a b q d x (op P a b q d y z)) ∧
      HasCM (op P a b q d)) ↔
    Grid.Support P ∧ Grid.Linked P a b ∧
    (∃ r s : Nat → G, ∀ m n i, q (b m n) (a i) = r (b m n) * s (a i)) ∧
    (Grid.Wide P ∨ Grid.Fits P a ∨ Grid.Extra P b) := by
  constructor
  · rintro ⟨d,r,t,u⟩
    have h := regularIff.mp r
    have c := (assocIff h).mp t
    exact ⟨h,c.linked,flatIff.mp (compatIff.mp c).2.1,(classification h c).mp u⟩
  · rintro ⟨h,l,f,t⟩
    obtain ⟨d,c⟩ := (admitsIff (q := q)).mpr ⟨l,flatIff.mpr f⟩
    exact ⟨d,regular a b q d h,assoc c,(classification h c).mpr t⟩

theorem infiniteLocalGroup (h : Grid.Support P) (c : Compat P a b q d) (cnt : Denumerable G) :
    Denumerable (S G) ∧ Regular (op P a b q d) ∧ NonInverse (op P a b q d) ∧
      Graded (op P a b q d) rank ∧ Lines (op P a b q d) rank row col ∧
      ∃ f : S G → S G, Function.Bijective f ∧
      Function.Bijective (fun x => op P a b q d x (f x)) ∧
      (∀ i m n, f (S.top i m n) = S.top i m n) ∧ (∀ i m n, f (S.bot i m n) = S.bot i m n) :=
  ⟨denumerable cnt.1,regular a b q d h,nonInverse P a b q d,graded h c,coordinates h c,
    unlimited h cnt⟩

theorem changingConnection [Numbered G] (h : Grid.Support P) (q : Nat → Nat → G) :
    (Universal P q ↔ Grid.Wide P) ∧
    (Switchable P q ↔ ¬ Grid.Wide P ∧ (GoodRow P ∨ GoodCol P)) ∧
    (¬ Possible P q ↔ ¬ Grid.Wide P ∧ ¬ GoodRow P ∧ ¬ GoodCol P) := by
  refine ⟨universalIff h q,switchIff h q,?_⟩
  rw [possibleIff h q,not_or,not_or]

theorem twoThresholds [Numbered G] (k m : Nat) (hk : 0 < k) (q : Nat → Nat → G) :
    (HasCM (crossOp k m q) ↔ m ≤ k) ∧ (HasCM (dualOp k m q) ↔ m+1 ≤ k) :=
  thresholds k m hk q

theorem bitThresholds (k m : Nat) (hk : 0 < k) (q : Nat → Nat → Bool) :
    (¬ HasCM (fun x y : Bool => x * y)) ∧
    (HasCM (crossOp k m q) ↔ m ≤ k) ∧ (HasCM (dualOp k m q) ↔ m+1 ≤ k) :=
  ⟨noBit,thresholds k m hk q⟩

theorem bitUnit (h : Grid.Support P) (p : Grid.Linked P a b) :
    Compat P a b unitBit (fun _ _ _ => false) ∧
    (HasCM (op P a b unitBit (fun _ _ _ => false)) ↔ HasCM (Grid.op P a b)) := by
  have c : Compat P a b unitBit (fun _ _ _ => false) := ⟨p,fun _ _ _ _ _ _ => rfl⟩
  exact ⟨c,finiteReduction h c⟩

end Research
