import MirrorFinish
import Mirror

namespace Bi
open Layers Lift
open scoped Classical
noncomputable section

structure Stock {G : Type} [Grp G] (A : Act G) (W : T → Prop) : Prop where
  spare : Spare W
  left : ∀ i j w, Plenty A i j w → ∀ n, ∃ t, n < tn t ∧ W t ∧
    A.dom t j ∧ A.a t j = i ∧ A.u t j = w
  right : ∀ m, (¬ MissEnd A m) → ∀ n, ∃ t, n < tn t ∧ W t ∧
    A.ran t m ∧ A.b t m = m ∧ A.v t m = Grp.one

variable {G : Type} [Grp G] {A : Act G} {P : Nat → Nat → Prop} {q : Nat → Nat → G}

theorem fixedRight (c : Law P q A) {m : Nat} (h : ¬ MissEnd A m) :
    Unbd tn (fun t => A.ran t m ∧ A.b t m = m ∧ A.v t m = Grp.one) := by
  obtain ⟨C⟩ := Compact.Transpose.pairing
  let B := Mirror.act C A
  let R := fun t => B.dom t m ∧ B.a t m = m ∧ B.u t m = Grp.one
  have d : Unbd tn R := fixedAbundant (Mirror.law C c) ((Mirror.hit C m).mpr h)
  intro n
  obtain ⟨t,b,u⟩ := Mirror.swapLarge C R d n
  simp only [R,B,Mirror.act,Mirror.swapSwap] at u
  refine ⟨t,b,u.1,u.2.1,?_⟩
  have e := Grp.inv_mul (A.v t m)
  rw [u.2.2,Grp.one_mul] at e
  exact e

private theorem suffixLarge (p : Nat × Nat) : Unbd tn (fun t => t.2 = p) := by
  intro n
  refine ⟨(n+1,p),?_,rfl⟩
  simp only [tn,code]
  omega

/-- Reserve witnesses for the two actions and also two disjoint
families for the top fibres. All new positions avoid a finite prefix. -/
theorem stock [Numbered G] (c : Law P q A) (k : Nat) :
    ∃ W, Stock A W ∧ ∀ t, tn t ≤ k → W t := by
  let I := Nat × Nat × Nat × G
  let enc := fun p : I => code (p.1,code (p.2.1,code (p.2.2.1,tag p.2.2.2)))
  have inj : Function.Injective enc := by
    rintro ⟨a,i,j,x⟩ ⟨b,u,v,y⟩ e
    simp only [enc,codeInjective.eq_iff,tagInj.eq_iff,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl,rfl⟩ := e
    rfl
  let R : I → T → Prop
    | (0,i,_,_), t => t.1 = i
    | (1,i,j,_), t => t.2 = (i,j)
    | (2,i,j,w), t => Plenty A i j w → A.dom t j ∧ A.a t j = i ∧ A.u t j = w
    | (_+3,m,_,_), t => ¬ MissEnd A m → A.ran t m ∧ A.b t m = m ∧ A.v t m = Grp.one
  have many (p) : Unbd tn (R p) := by
    rcases p with ⟨_|_|_|b,i,j,w⟩
    · exact fun n => ⟨(i,n+1,0),codeBig i n,rfl⟩
    · exact suffixLarge (i,j)
    · intro n
      by_cases h : Plenty A i j w
      · obtain ⟨t,b,d⟩ := h n
        exact ⟨t,b,fun _ => d⟩
      exact ⟨(0,n+1,0),codeBig _ _,fun u => (h u).elim⟩
    · intro n
      by_cases h : ¬ MissEnd A i
      · obtain ⟨t,u,d⟩ := fixedRight c h n
        exact ⟨t,u,fun _ => d⟩
      exact ⟨(0,n+1,0),codeBig _ _,fun v => (h v).elim⟩
  let ix := fun z : I × Nat => code (enc z.1,z.2)
  have ii : Function.Injective ix := by
    rintro ⟨p,n⟩ ⟨r,m⟩ e
    simpa only [ix,codeInjective.eq_iff,Prod.mk.injEq,inj.eq_iff] using e
  let req := fun p : I × Nat => fun t => p.2 < tn t ∧ k < tn t ∧ R p.1 t
  have supply (p) : Unbd tn (req p) := by
    intro n
    obtain ⟨t,b,d⟩ := many p.1 (n+k+p.2)
    exact ⟨t,by omega,by omega,by omega,d⟩
  obtain ⟨f,fi,ok⟩ := allocate ix ii req supply
  let W := fun t => tn t ≤ k ∨ ∃ p : I × Nat, 2 ≤ p.1.1 ∧ f p = t
  have spare (p : I × Nat) (s : p.1.1 < 2) : ¬ W (f p) := by
    rintro (h | ⟨a,u,e⟩)
    · exact Nat.not_lt_of_ge h (ok p).2.1
    · rw [fi e] at u
      exact Nat.not_lt_of_ge u s
  refine ⟨W,⟨⟨?_,?_⟩,?_,?_⟩,fun _ l => .inl l⟩
  · intro i n
    let p : I × Nat := ((0,i,0,Grp.one),n)
    exact ⟨f p,(ok p).1,(ok p).2.2,spare p (Nat.zero_lt_succ _)⟩
  · rintro ⟨i,j⟩ n
    let p : I × Nat := ((1,i,j,Grp.one),n)
    exact ⟨f p,(ok p).1,(ok p).2.2,spare p (Nat.lt_succ_self _)⟩
  · intro i j w h n
    let p : I × Nat := ((2,i,j,w),n)
    exact ⟨f p,(ok p).1,.inr ⟨p,Nat.le_refl _,rfl⟩,(ok p).2.2 h⟩
  · intro m h n
    let p : I × Nat := ((3,m,0,Grp.one),n)
    exact ⟨f p,(ok p).1,.inr ⟨p,Nat.le_succ _,rfl⟩,(ok p).2.2 h⟩

end
end Bi
