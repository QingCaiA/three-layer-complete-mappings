import Duality
import Orbit
import Supply

namespace Bi.Mirror
open Layers Lift Compact.Transpose
open scoped Classical
noncomputable section

/-- In the opposite semigroup the right argument of a pair becomes
the left argument. The new permutation is exactly the inverse. -/
theorem inverseCM {X : Type} {p : X → X → X} (cm : HasCM p) :
    HasCM (fun x y => p y x) := by
  obtain ⟨f,hf,hp⟩ := cm
  let g := fun x => (hf.2 x).choose
  have gf (x) : g (f x) = x := hf.1 (hf.2 (f x)).choose_spec
  have fg (x) : f (g x) = x := (hf.2 x).choose_spec
  refine ⟨g,⟨fun {x y} e => (fg x).symm.trans ((congrArg f e).trans (fg y)),
    fun x => ⟨f x,gf x⟩⟩,?_,?_⟩
  · intro x y e
    obtain ⟨s,rfl⟩ := hf.2 x
    obtain ⟨t,rfl⟩ := hf.2 y
    change p (g (f s)) (f s) = p (g (f t)) (f t) at e
    rw [gf,gf] at e
    exact congrArg f (hp.1 e)
  · intro y
    obtain ⟨x,h⟩ := hp.2 y
    refine ⟨f x,?_⟩
    change p (g (f x)) (f x) = y
    rw [gf]
    exact h

theorem oppositeCM {X : Type} (p : X → X → X) :
    HasCM p ↔ HasCM (fun x y => p y x) :=
  ⟨inverseCM,inverseCM⟩

theorem transport {X : Type} {p r : X → X → X} (v : X → X)
    (inv : ∀ x, v (v x) = x)
    (anti : ∀ x y, v (p x y) = r (v y) (v x)) (cm : HasCM p) : HasCM r := by
  obtain ⟨g,hg,hp⟩ := inverseCM cm
  have bij {g h : X → X} (b : Function.Bijective g)
      (e : ∀ x, h (v x) = v (g x)) : Function.Bijective h := by
    have vi : Function.Injective v :=
      fun {x y} s => (inv x).symm.trans ((congrArg v s).trans (inv y))
    constructor
    · intro x y s
      have t : v (g (v x)) = v (g (v y)) := by rw [← e,← e,inv,inv,s]
      exact vi (b.1 (vi t))
    · intro y
      obtain ⟨x,hx⟩ := b.2 (v y)
      exact ⟨v x,by rw [e,hx,inv]⟩
  let f := fun x => v (g (v x))
  have emit (x) : f (v x) = v (g x) := by unfold f; rw [inv]
  refine ⟨f,bij hg emit,bij hp ?_⟩
  intro x
  change r (v x) (f (v x)) = v (p (g x) x)
  rw [emit,anti]

theorem antiIff {X : Type} {p r : X → X → X} (v : X → X)
    (inv : ∀ x, v (v x) = x)
    (anti : ∀ x y, v (p x y) = r (v y) (v x)) : HasCM p ↔ HasCM r := by
  refine ⟨transport v inv anti,transport v inv ?_⟩
  intro x y
  have h := anti (v y) (v x)
  rw [inv,inv] at h
  rw [← h,inv]

variable (C : Pairing)

def swapT (t : T) : T := (C.pack t.2,C.unpack t.1)

theorem swapSwap (t : T) : swapT C (swapT C t) = t := by
  simp only [swapT,C.decode,C.encode]

theorem swapMul (t s : T) : swapT C (mulT t s) = mulT (swapT C s) (swapT C t) := rfl

variable {P : Nat → Nat → Prop}

theorem wide : Grid.Wide (Compact.Transpose.flip P) ↔ Grid.Wide P := by
  constructor <;> intro h n <;> obtain ⟨l,j,u,v,p⟩ := h n <;> exact ⟨j,l,v,u,p⟩

theorem deep (l : Nat) : Grid.Deep (Compact.Transpose.flip P) l ↔ Grid.Rich P l := Iff.rfl

theorem rich (j : Nat) : Grid.Rich (Compact.Transpose.flip P) j ↔ Grid.Deep P j := Iff.rfl

variable {G : Type} {q : Nat → Nat → G} {A : Act G} [Grp G]

/-- Identify Gᵒᵖ with G using inversion, on sandwich entries,
left multipliers, right multipliers and element labels alike. -/
def act (A : Act G) : Act G where
  dom t := A.ran (swapT C t)
  a t := A.b (swapT C t)
  u t i := Grp.inv (A.v (swapT C t) i)
  ran t := A.dom (swapT C t)
  b t := A.a (swapT C t)
  v t l := Grp.inv (A.u (swapT C t) l)

theorem law (c : Law P q A) : Law (Compact.Transpose.flip P) (label q) (act C A) where
  ld t s j := c.rd (swapT C s) (swapT C t) j
  left t s j h := by
    obtain ⟨e,d⟩ := c.right (swapT C s) (swapT C t) j h
    exact ⟨e,(congrArg Grp.inv d).trans (invMul _ _)⟩
  rd t s l := c.ld (swapT C s) (swapT C t) l
  right t s l h := by
    obtain ⟨e,d⟩ := c.left (swapT C s) (swapT C t) l h
    exact ⟨e,(congrArg Grp.inv d).trans (invMul _ _)⟩
  link t l j := (c.link (swapT C t) j l).symm
  label t l j d p := by
    obtain ⟨u,v⟩ := (c.link (swapT C t) j l).mpr ⟨d,p⟩
    have h := congrArg Grp.inv (c.label (swapT C t) j l u v)
    rw [invMul,invMul] at h
    exact h.symm

theorem twiceAct (A : Act G) : act C (act C A) = A := by
  cases A
  simp only [act,swapSwap,invInv]

theorem laws : Law (Compact.Transpose.flip P) (label q) (act C A) ↔ Law P q A := by
  refine ⟨fun c => ?_,law C⟩
  have h := law C c
  have e : label (label q) = q := by funext i j; exact invInv _
  rw [twiceAct,e] at h
  exact h

theorem hit (m : Nat) : Hit (act C A) m ↔ ¬ MissEnd A m := by
  constructor
  · rintro ⟨t,l,d,e⟩ h
    exact h (swapT C t) l d e
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro t l d e
    apply no
    refine ⟨swapT C t,l,?_⟩
    simp only [act,swapSwap]
    exact ⟨d,e⟩

theorem miss (i : Nat) : MissEnd (act C A) i ↔ ¬ Hit A i := by
  constructor
  · rintro h ⟨t,j,d,e⟩
    have v := h (swapT C t) j
    simp only [act,swapSwap] at v
    exact v d e
  · intro no t l d e
    exact no ⟨swapT C t,l,d,e⟩

theorem gaps : Gaps (act C A) ↔ ∀ n, ∃ i, n < i ∧ ¬ Hit A i := by
  simp only [Gaps,miss]

theorem hits : (∀ n, ∃ i, n < i ∧ ¬ MissEnd (act C A) i) ↔ ∀ n, ∃ i, n < i ∧ Hit A i := by
  simp only [miss,Classical.not_not]

/-- The reindexing need not preserve the numerical size of an index.
Finitely many new codes account for only finitely many old witnesses. -/
theorem swapBound (n : Nat) : ∃ b, ∀ t, tn t ≤ n → tn (swapT C t) ≤ b := by
  have choose (i : Nat) : ∃ k, ∀ t, tn t = i → tn (swapT C t) ≤ k := by
    by_cases h : ∃ t, tn t = i
    · obtain ⟨s,rfl⟩ := h
      exact ⟨tn (swapT C s),fun t e =>
        Nat.le_of_eq (congrArg (fun x => tn (swapT C x)) (tnInj e))⟩
    · exact ⟨0,fun t e => (h ⟨t,e⟩).elim⟩
  obtain ⟨b,h⟩ := Grid.finiteBound (fun i => (choose i).choose) n
  exact ⟨b,fun t d => Nat.le_trans ((choose _).choose_spec t rfl) (h _ d)⟩

theorem swapLarge (R : T → Prop) (h : Unbd tn R) : Unbd tn (fun s => R (swapT C s)) := by
  intro n
  obtain ⟨b,bd⟩ := swapBound C n
  obtain ⟨t,u,d⟩ := h b
  refine ⟨swapT C t,?_,by simpa only [swapSwap] using d⟩
  apply Nat.lt_of_not_ge
  intro k
  have e := bd _ k
  rw [swapSwap] at e
  exact Nat.not_lt_of_ge e u

theorem reach (i j : Nat) : Reach (act C A) i j ↔
    ∀ n, ∃ t, n < tn t ∧ A.ran t j ∧ A.b t j = i := by
  let R := fun t => A.ran t j ∧ A.b t j = i
  refine ⟨fun d => ?_,swapLarge C R⟩
  have v := swapLarge C (fun s => R (swapT C s)) d
  simp only [swapSwap] at v
  exact v

theorem hall : Hall (Compact.Transpose.flip P) (act C A) ↔
    ∀ X : Nat → Prop, (∃ b, ∀ m, X m → m ≤ b) →
      Count.FitsIn X (fun l => Grid.Rich P l ∨
        ∃ m, X m ∧ ∀ n, ∃ t, n < tn t ∧ A.ran t l ∧ A.b t l = m) := by
  simp only [Hall,deep,reach]

end
end Bi.Mirror
