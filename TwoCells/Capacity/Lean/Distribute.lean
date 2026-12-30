import Pool
import PoolPlan
namespace Bi
open Lift Layers
open scoped Classical

variable {G : Type} [Grp G] [Numbered G] {P : Nat → Nat → Prop} {A : Act G}

theorem distribute (q : Nat → Nat → G)
    (many : ∀ n, ∃ i, n < i ∧ Hit A i)
    (π : Nat → Nat) (bij : Function.Bijective π)
    (law : ∀ m, ¬ Grid.Rich P (π m) → ∀ t, A.ran t (π m) ∧ A.b t (π m) = m) :
    Reserve P q A := by
  obtain ⟨C,d,hits,inf,free⟩ := pool (P := P) many
  let R := fun z : Nat × G × Nat => fun j =>
    Grid.Rich P (π z.2.2) → ¬ C j ∧ P (π z.2.2) j
  have supply (z) : Unbd id (R z) := by
    intro n
    by_cases h : Grid.Rich P (π z.2.2)
    · obtain ⟨j,b,v,p⟩ := free _ h n
      exact ⟨j,b,fun _ => ⟨v,p⟩⟩
    · exact ⟨n+1,Nat.lt_succ_self _,fun u => (h u).elim⟩
  let enc := fun z : Nat × G × Nat => code (z.1,code (tag z.2.1,z.2.2))
  have encInj : Function.Injective enc := by
    rintro ⟨i,g,m⟩ ⟨k,w,n⟩ e
    simpa only [enc,codeInjective.eq_iff,Prod.mk.injEq,tagInj.eq_iff] using e
  obtain ⟨f,inj,ok⟩ := allocate enc encInj R supply
  let active := fun i m => C i ∨ Grid.Rich P (π m)
  let special := fun i (g : G) m => C i ∧ d i = m ∧ g = Grp.one
  let F := fun i (g : G) m => if C i then (i,g) else
    (f (i,g,m),Grp.inv (q (π m) (f (i,g,m))))
  have inside (i g m) (c : C i) : F i g m = (i,g) := ite_eq_left c
  have outside (i g m) (c : ¬ C i) (a : active i m) : ¬ C (F i g m).1 := by
    unfold F
    rw [ite_eq_right c]
    exact (ok (i,g,m) (a.resolve_left c)).1
  have unique (i g k w m) (a : active i m) (b : active k m) (e : F i g m = F k w m) :
      i = k ∧ g = w := by
    by_cases ci : C i <;> by_cases ck : C k
    · rw [inside _ _ _ ci,inside _ _ _ ck] at e
      exact Prod.mk.inj e
    · have t := outside k w m ck b
      rw [← e,inside _ _ _ ci] at t
      exact (t ci).elim
    · have t := outside i g m ci a
      rw [e,inside _ _ _ ck] at t
      exact (t ck).elim
    · unfold F at e
      rw [ite_eq_right ci,ite_eq_right ck] at e
      have p := inj (congrArg Prod.fst e)
      exact ⟨(Prod.mk.inj p).1,(Prod.mk.inj (Prod.mk.inj p).2).1⟩
  let Y := fun m j y => ¬ ∃ i g, active i m ∧ ¬ special i g m ∧ F i g m = (j,y)
  have own (i : Nat) (c : C i) : Y (d i) i Grp.one := by
    rintro ⟨k,w,b,r,e⟩
    obtain ⟨rfl,rfl⟩ := unique k w i Grp.one (d i) b (.inl c)
      (e.trans (inside _ _ _ c).symm)
    exact r ⟨c,rfl,rfl⟩
  obtain ⟨j,y,into,one,onto⟩ := fillPool inf Y own
  let H := fun i g m => if special i g m then (j i,y i) else F i g m
  have normal (i g m) (a : active i m) (no : ¬ special i g m) :
      ¬ Y m (F i g m).1 (F i g m).2 := fun z => z ⟨i,g,a,no,rfl⟩
  refine ⟨C,d,π,fun i g m => (H i g m).1,fun i g m => (H i g m).2,hits,bij,law,?_,?_,?_,?_⟩
  · intro i g m ci no
    have t : ¬ special i g m := fun z => no z.2
    simp only [H,t,ite_false,inside i g m ci,and_self]
  · intro i g m ci r
    have t : ¬ special i g m := fun z => ci z.1
    simp only [H,t,ite_false,F,ci,and_true]
    exact (ok (i,g,m) r).2
  · intro i g k w m a b ej ey
    have e : H i g m = H k w m := Prod.ext ej ey
    unfold H at e
    split at e <;> split at e
    · rename_i x z
      obtain ⟨p,v⟩ := Prod.mk.inj e
      exact ⟨one i k x.1 z.1 (x.2.1.trans z.2.1.symm) p v,x.2.2.trans z.2.2.symm⟩
    · rename_i x z
      have t := normal _ _ _ b z
      rw [← e,← x.2.1] at t
      exact (t (into i x.1)).elim
    · rename_i x z
      have t := normal _ _ _ a x
      rw [e,← z.2.1] at t
      exact (t (into k z.1)).elim
    · exact unique _ _ _ _ _ a b e
  · intro m a v
    by_cases u : Y m a v
    · obtain ⟨i,c,rfl,rfl,rfl⟩ := onto _ _ _ u
      have s : special i Grp.one (d i) := ⟨c,rfl,rfl⟩
      exact ⟨i,Grp.one,.inl c,by simp [H,s],by simp [H,s]⟩
    · obtain ⟨i,g,t,n,e⟩ := Classical.byContradiction u
      exact ⟨i,g,t,by simp [H,n,e],by simp [H,n,e]⟩

end Bi
