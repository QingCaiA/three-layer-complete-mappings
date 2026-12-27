import CapacityCount

/-!
Move the finitely many exceptional destinations to fresh positions, one
batch per suffix. Missed source indices keep their assigned deep columns.
-/

namespace Grid
open Layers

theorem spread (P : Nat → Nat → Prop) (a : Nat → Nat) (nw : ¬ Wide P)
    (π : Nat → Nat) (bij : Function.Bijective π) (d : ∀ i, Miss a i → Deep P (π i)) :
    ∃ q : Nat → Nat → Nat, (∀ m, Function.Bijective (q m)) ∧
      (∀ i m, Miss a i → q m i = π i) ∧
      (∀ i m n, ¬ Miss a i → Miss a (q m i) → Miss a (q n i) → m = n) := by
  classical
  obtain ⟨_,k,_,small⟩ := narrow nw
  obtain ⟨b,hb⟩ := finiteSlots k (Miss a)
    (fun _ => ⟨π,bij.1,fun i _ t => small _ (d i t)⟩)
  obtain ⟨c,hc⟩ := finiteSlots (b+1) (fun i => Miss a (π i))
    (fun _ => ⟨π,bij.1,fun i _ t => Nat.lt_succ_of_le (hb _ t)⟩)
  let E := fun i => ¬ Miss a i ∧ Miss a (π i)
  let slot := fun m i : Nat => b+c+1+code (i,m)
  have different {m n i j} (e : slot m i = slot n j) : i = j ∧ m = n :=
    Prod.mk.inj (codeInjective (Nat.add_left_cancel e))
  have large (m i) : ¬ Miss a (slot m i) := by
    intro h
    have := hb _ h
    unfold slot at this
    omega
  have fresh (m i) : ¬ E (slot m i) := by
    intro h
    have := hc _ h.2
    unfold slot at this
    omega
  let s := fun m i => if E i then slot m i else
    if h : ∃ j, E j ∧ slot m j = i then h.choose else i
  have out (m i) (e : E i) : s m i = slot m i := by
    unfold s
    rw [ite_eq_left e]
  have back (m i) (e : E i) : s m (slot m i) = i := by
    have h : ∃ j, E j ∧ slot m j = slot m i := ⟨i,e,rfl⟩
    unfold s
    rw [ite_eq_right (fresh m i),dite_eq_left h]
    exact (different h.choose_spec.2).1
  have fixed (m i) (e : Miss a i) : s m i = i := by
    have u : ¬ E i := fun t => t.1 e
    have v : ¬ ∃ j, E j ∧ slot m j = i := by
      rintro ⟨j,_,rfl⟩
      exact large m j e
    unfold s
    rw [ite_eq_right u,dite_eq_right v]
  have invol (m i) : s m (s m i) = i := by
    by_cases t : E i
    · rw [out m i t,back m i t]
    by_cases v : ∃ j, E j ∧ slot m j = i
    · obtain ⟨j,hj,rfl⟩ := v
      rw [back m j hj,out m j hj]
    · have e : s m i = i := by
        unfold s
        rw [ite_eq_right t,dite_eq_right v]
      rw [e,e]
  have recover (i m) (u : ¬ Miss a i) (v : Miss a (π (s m i))) : slot m (s m i) = i := by
    have e : ¬ Miss a (s m i) := by
      intro t
      have h := (invol m i).symm.trans (fixed m _ t)
      exact u (h.symm ▸ t)
    exact (out m _ ⟨e,v⟩).symm.trans (invol m i)
  refine ⟨fun m i => π (s m i),fun m => ⟨?_,?_⟩,?_,?_⟩
  · intro i j e
    exact (invol m i).symm.trans ((congrArg (s m) (bij.1 e)).trans (invol m j))
  · intro j
    obtain ⟨i,rfl⟩ := bij.2 j
    exact ⟨s m i,congrArg π (invol m i)⟩
  · exact fun i m t => congrArg π (fixed m i t)
  · exact fun i m n u v w => (different ((recover i m u v).trans (recover i n u w).symm)).2

end Grid
