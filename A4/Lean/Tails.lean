import Window
import Branches

namespace Bi.Window
open Layers Lift

variable {G : Type} {P : Nat → Nat → Prop} {A : Act G}

theorem uniformL (u : Common A) : UniformL A := by
  intro t s j
  obtain ⟨d,a,_⟩ := u t s
  rw [d,a]
  exact ⟨Iff.rfl,fun _ => rfl⟩

theorem uniformR (u : Common A) : UniformR A := by
  intro t s j
  obtain ⟨_,_,_,r,b,_⟩ := u t s
  rw [r,b]
  exact ⟨Iff.rfl,fun _ => rfl⟩

variable [Grp G] {q : Nat → Nat → G}

theorem tailLeft (c : Law P q A) (u : Common A) (m : ¬ Holes A) :
    ∃ r, ∀ t j, r < j → A.dom t j ∧ A.a t j = j ∧ A.u t j = Grp.one := by
  have b : ∃ r, ∀ j, r < j → Hit A j := by
    apply Classical.byContradiction
    intro z
    apply m
    intro n
    exact Classical.byContradiction fun bad => z ⟨n,fun i hi =>
      Classical.byContradiction fun x => bad ⟨i,hi,x⟩⟩
  obtain ⟨r,h⟩ := b
  refine ⟨r,fun t j gt => ?_⟩
  obtain ⟨s,_,a⟩ := fixedAbundant c (h _ gt) 0
  obtain ⟨d,e,v,_⟩ := u t s
  rw [d,e,v]
  exact a

theorem tailRight (c : Law P q A) (u : Common A) (m : ¬ Gaps A) :
    ∃ r, ∀ t l, r < l → A.ran t l ∧ A.b t l = l ∧ A.v t l = Grp.one := by
  have b : ∃ r, ∀ k, r < k → ∃ s l, A.ran s l ∧ A.b s l = k := by
    apply Classical.byContradiction
    intro z
    apply m
    intro n
    exact Classical.byContradiction fun bad => z ⟨n,fun i hi =>
      Classical.byContradiction fun x => bad ⟨i,hi,fun t l d e => x ⟨t,l,d,e⟩⟩⟩
  obtain ⟨r,h⟩ := b
  refine ⟨r,fun t k gt => ?_⟩
  obtain ⟨s,l,d,rfl⟩ := h k gt
  obtain ⟨_,_,_,r',b',v'⟩ := u t s
  rw [r',b',v']
  have w := c.right s s l d
  refine ⟨((c.rd s s l).mp d).2,w.1.symm,?_⟩
  have e : A.v s l = A.v s l * A.v s (A.b s l) := w.2
  have z := congrArg (fun x => Grp.inv (A.v s l) * x) e.symm
  simpa only [← Grp.assoc,Grp.inv_mul,Grp.one_mul] using z

theorem tails (c : Law P q A) (u : Common A) (nw : ¬ Grid.Wide P)
    (x : ¬ Holes A) (y : ¬ Gaps A) : ∃ n, Tail P A n := by
  obtain ⟨s,v⟩ := tailLeft c u x
  obtain ⟨t,w⟩ := tailRight c u y
  obtain ⟨a,b,d,h⟩ := Grid.narrow nw
  obtain ⟨e,f,r,k⟩ := Grid.narrow (Grid.transposeNarrow nw)
  refine ⟨s+t+a+b+e+f,fun u j hj => v u j (by omega),fun u l hl => w u l (by omega),?_,?_⟩
  · intro l j gt p
    have z := d l j (by omega) p
    have := h j z
    exact ⟨by omega,z⟩
  · intro l j gt p
    have z := r j l (by omega) p
    have := k l z
    exact ⟨by omega,z⟩

end Bi.Window
