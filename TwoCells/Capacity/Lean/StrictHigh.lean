import Weave

namespace Bi.Weave
open Lift Lift.S

variable {G : Type}

def Injury (I : Nat → Prop) (r : Net G) (i : Nat) (g : G) (m : Nat) :=
  ¬ I i ∧ ¬ O r (mid i g m) ∧ R r (mid i g m)

variable [Grp G]

def High (I : Nat → Prop) (d : Nat) (r : Net G) :=
  ∀ i g m, Injury I r i g m → ¬ L r (mid i Grp.one d) ∧
    ∀ y k, Injury I r i y k → g = y ∧ m = k

variable {I : Nat → Prop} {d : Nat} {r : Net G} {a b z : S G}

/-- At most one pending request on each outside line may lose its
    identical right operand. Keep its designated left operand in reserve. -/
theorem keepHigh (h : High I d r)
    (safeL : ∀ i g m, Injury I r i g m → mid i Grp.one d = a → mid i g m = z)
    (safeR : ∀ i g m, ¬ I i → mid i g m = b → mid i g m = z ∨
      (¬ L r (mid i Grp.one d) ∧ mid i Grp.one d ≠ a ∧ ∀ y k, ¬ R r (mid i y k))) :
    High I d (put r a b z) := by
  intro i g m w
  have splitCase (y k) (u : Injury I (put r a b z) i y k) :
      Injury I r i y k ∨ (mid i y k = b ∧ ¬ L r (mid i Grp.one d) ∧
        mid i Grp.one d ≠ a ∧ ∀ x l, ¬ R r (mid i x l)) := by
    obtain ⟨no,ne⟩ := pending u.2.1
    rcases oldR u.2.2 with v|e
    · exact .inl ⟨u.1,no,v⟩
    exact .inr ⟨e,(safeR i y k u.1 e).resolve_left ne⟩
  rcases splitCase g m w with old|⟨eq,free,ne,none⟩
  · refine ⟨fun t => (oldL t).elim (h i g m old).1
      (fun e => (pending w.2.1).2 (safeL i g m old e)),?_⟩
    intro y k u
    rcases splitCase y k u with v|⟨_,_,_,no⟩
    · exact (h i g m old).2 y k v
    exact (no _ _ old.2.2).elim
  refine ⟨fun t => (oldL t).elim free ne,?_⟩
  intro y k u
  rcases splitCase y k u with v|⟨e,_⟩
  · exact (none _ _ v.2.2).elim
  exact (mid.inj (eq.trans e.symm)).2

theorem highFresh {n : Nat} (v : ∀ x, n < ht x → ¬ L r x ∧ ¬ R r x ∧ ¬ O r x)
    (hj : ∀ i g m, mid i g m = b → n < i ∧ mid i Grp.one d ≠ a) :
    ∀ i g m, ¬ I i → mid i g m = b → mid i g m = z ∨
      (¬ L r (mid i Grp.one d) ∧ mid i Grp.one d ≠ a ∧ ∀ y k, ¬ R r (mid i y k)) := by
  intro i g m _ e
  obtain ⟨large,ne⟩ := hj _ _ _ e
  have big (y : G) (k : Nat) : n < ht (mid i y k) :=
    Nat.lt_of_lt_of_le large (Nat.le_max_left _ _)
  exact .inr ⟨(v _ (big _ _)).1,ne,fun y k => (v _ (big y k)).2.1⟩

end Bi.Weave
