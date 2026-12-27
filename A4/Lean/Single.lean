import Orbit

namespace Bi
open Layers Lift Lift.Count
open scoped Classical

variable {G : Type} {P : Nat → Nat → Prop} {A : Act G}

/-- Only the partial first-coordinate map is assumed independent of the
top element. There is no uniformity condition on either set of labels. -/
def UniformL (A : Act G) : Prop :=
  ∀ t s j, (A.dom t j ↔ A.dom s j) ∧ (A.dom t j → A.a t j = A.a s j)

namespace Single

theorem atTop (u : UniformL A) (s : T) (i j : Nat) :
    Reach A i j ↔ A.dom s j ∧ A.a s j = i := by
  constructor
  · intro r
    obtain ⟨t,_,d,e⟩ := r 0
    exact ⟨(u _ _ _).1.mp d,((u t s j).2 d).symm.trans e⟩
  · rintro ⟨d,e⟩ n
    let t : T := (0,n+1,0)
    exact ⟨t,codeBig _ _,(u s t j).1.mp d,((u s t j).2 d).symm.trans e⟩

theorem full {n : Nat} {f : Nat → Nat} (into : ∀ i, i < n → f i < n)
    (inj : ∀ i j, i < n → j < n → f i = f j → i = j)
    (j : Nat) (hj : j < n) : ∃ i, i < n ∧ f i = j := by
  apply Classical.byContradiction
  intro no
  have le := Grid.sizeBound n (n-1) (fun i => Grid.swap j (n-1) (f i))
    (fun i hi => by
      have ne : f i ≠ j := fun eq => no ⟨i,hi,eq⟩
      have := into i hi
      simp only [Grid.swap,ite_eq_right ne]
      split <;> omega)
    (fun i k a b h => inj i k a b ((Grid.swapBij _ _).1 h))
  omega

theorem tail (nw : ¬ Grid.Wide P) (h : Hall P A) :
    ∃ n, (∀ j, Grid.Deep P j → j < n) ∧ ∀ j, n ≤ j → Hit A j := by
  obtain ⟨_,k,_,deep⟩ := Grid.narrow nw
  obtain ⟨r,b⟩ := Grid.finiteSlots k (fun i => ¬ Hit A i) (fun n => by
    let X := fun i => i ≤ n ∧ ¬ Hit A i
    obtain ⟨f,into,inj⟩ := h X ⟨n,fun _ u => u.1⟩
    obtain ⟨π,p,e⟩ := Grid.extendPrefix X f inj (n+1)
    refine ⟨π,p.1,fun i hi t => ?_⟩
    rw [e i (Nat.lt_succ_of_le hi) ⟨hi,t⟩]
    rcases into i ⟨hi,t⟩ with d|⟨j,v,g⟩
    · exact deep _ d
    · exact (v.2 (reaches g)).elim)
  refine ⟨max k (r+1),fun j d => Nat.lt_of_lt_of_le (deep _ d) (Nat.le_max_left _ _),?_⟩
  intro j hj
  exact Classical.byContradiction fun m => by have := b j m; omega

variable [Grp G] {q : Nat → Nat → G}

theorem force (c : Law P q A) (nw : ¬ Grid.Wide P) (u : UniformL A)
    (s : T) (h : Hall P A) :
    (∀ j, ¬ Grid.Deep P j → A.dom s j) ∧
      ∀ j k, ¬ Grid.Deep P j → ¬ Grid.Deep P k → A.a s j = A.a s k → j = k := by
  obtain ⟨r,small,big⟩ := tail nw h
  let ok := fun (X : Nat → Prop) j => Grid.Deep P j ∨ ∃ i, X i ∧ Reach A i j
  have close {N : Nat} (hn : r ≤ N) {X : Nat → Prop}
      (x : ∀ i, X i → i < N) (j : Nat) (v : ok X j) : j < N := by
    rcases v with d|⟨i,a,y⟩
    · exact Nat.lt_of_lt_of_le (small j d) hn
    apply Nat.lt_of_not_ge
    intro le
    have e := (atTop u s _ _).mp (selfReach c (big j (Nat.le_trans hn le)))
    have t := (atTop u s _ _).mp y
    exact Nat.not_lt_of_ge le ((t.2.symm.trans e.2) ▸ x i a)
  have dom (j : Nat) (d : ¬ Grid.Deep P j) : A.dom s j := by
    let n := max r (j+1)
    obtain ⟨f,into,inj⟩ := h (fun i => i < n) ⟨n,fun _ t => Nat.le_of_lt t⟩
    obtain ⟨i,t,e⟩ := full
      (fun i hi => close (Nat.le_max_left r (j+1)) (fun _ a => a) (f i) (into i hi))
      inj j (by omega)
    have z := into i t
    rw [e] at z
    obtain ⟨k,_,w⟩ := z.resolve_left d
    exact ((atTop u s _ _).mp w).1
  refine ⟨dom,?_⟩
  intro j k dj dk e
  let a := A.a s j
  let N := r+j+k+a+1
  let X := fun i => i < N ∧ i ≠ a
  obtain ⟨f,into,inj⟩ := h X ⟨N,fun _ t => Nat.le_of_lt t.1⟩
  have avoid (i : Nat) (t : X i) (l : Nat) (d : ¬ Grid.Deep P l)
      (eq : A.a s l = a) : f i ≠ l := by
    intro w
    have z := into i t
    rw [w] at z
    obtain ⟨m,v,b⟩ := z.resolve_left d
    exact v.2 (((atTop u s _ _).mp b).2.symm.trans eq)
  let g := fun i => if i = a then j else f i
  have inG (i) (hi : i < N) : g i < N := by
    unfold g
    split
    · unfold N; omega
    · rename_i ne
      exact close (N := N) (X := X) (by unfold N; omega) (fun _ t => t.1) _ (into i ⟨hi,ne⟩)
  have injG (i w) (hi : i < N) (hw : w < N) (z : g i = g w) : i = w := by
    unfold g at z
    split at z <;> split at z
    · omega
    · rename_i _ ne
      exact (avoid w ⟨hw,ne⟩ j dj rfl z.symm).elim
    · rename_i ne _
      exact (avoid i ⟨hi,ne⟩ j dj rfl z).elim
    · rename_i ni nw'
      exact inj i w ⟨hi,ni⟩ ⟨hw,nw'⟩ z
  obtain ⟨i,hi,v⟩ := full inG injG k (by unfold N; omega)
  unfold g at v
  split at v
  · exact v
  · rename_i ne
    exact (avoid i ⟨hi,ne⟩ k dk e.symm v).elim

/-- Displaced non-deep columns land in distinct deep columns. Swapping
each such pair gives a single global permutation. -/
theorem swaps (c : Law P q A) (s : T)
    (dom : ∀ j, ¬ Grid.Deep P j → A.dom s j)
    (inj : ∀ j k, ¬ Grid.Deep P j → ¬ Grid.Deep P k → A.a s j = A.a s k → j = k) :
    ∃ f : Nat → Nat, (∀ i, f (f i) = i) ∧ ∀ j, ¬ Grid.Deep P j → f j = A.a s j := by
  let R := fun i => ∃ j, ¬ Grid.Deep P j ∧ A.a s j = i
  let f := fun i => if Grid.Deep P i then (if h : R i then h.choose else i) else A.a s i
  have act (i) (n : ¬ Grid.Deep P i) : f i = A.a s i := ite_eq_right n
  have back (i) (n : ¬ Grid.Deep P i) : f (A.a s i) = i := by
    by_cases d : Grid.Deep P (A.a s i)
    · have t : R (A.a s i) := ⟨i,n,rfl⟩
      unfold f
      rw [ite_eq_left d,dite_eq_left t]
      exact inj _ _ t.choose_spec.1 n t.choose_spec.2
    · rw [act _ d]
      have p : A.dom (mulT s s) i := dom i n
      have e : A.a s i = A.a s (A.a s i) := (c.left s s i p).1
      exact e.symm.trans (inj _ _ d n e.symm)
  refine ⟨f,?_,act⟩
  intro i
  by_cases d : Grid.Deep P i
  · have e : f i = (if h : R i then h.choose else i) := ite_eq_left d
    by_cases t : R i
    · rw [dite_eq_left t] at e
      rw [e,act _ t.choose_spec.1,t.choose_spec.2]
    · rw [dite_eq_right t] at e
      rw [e,e]
  · rw [act _ d,back _ d]

end Single

variable [Grp G] {q : Nat → Nat → G}

theorem simplifyHall (c : Law P q A) (nw : ¬ Grid.Wide P) (u : UniformL A) (s : T) :
    Hall P A ↔ ((∀ j, ¬ Grid.Deep P j → A.dom s j) ∧
      ∀ j k, ¬ Grid.Deep P j → ¬ Grid.Deep P k → A.a s j = A.a s k → j = k) := by
  refine ⟨Single.force c nw u s,?_⟩
  rintro ⟨d,h⟩
  obtain ⟨f,inv,act⟩ := Single.swaps c s d h
  intro X _
  refine ⟨f,?_,fun i j _ _ e =>
    (inv i).symm.trans ((congrArg f e).trans (inv j))⟩
  intro i hi
  by_cases deep : Grid.Deep P (f i)
  · exact .inl deep
  · exact .inr ⟨i,hi,(Single.atTop u s _ _).mpr
      ⟨d _ deep,(act _ deep).symm.trans (inv i)⟩⟩

end Bi
