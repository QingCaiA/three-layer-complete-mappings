import AllRequests
import FloorStart
import MirrorZero
import MirrorWide

namespace Bi
open Layers Lift Lift.S Compact.Transpose
open scoped Classical

variable {G : Type} [Grp G] {P : Nat → Nat → Prop} {A : Act G}
  {q : Nat → Nat → G} {I J : Nat → Prop}

structure Frame (P : Nat → Nat → Prop) (A : Act G) (I J : Nat → Prop) : Prop where
  cs : ClosedSide A I
  bj : Bdd J
  hj : ∀ m, ¬ J m → ¬ MissEnd A m
  di : ∀ j, Grid.Deep P j → I j
  dj : ∀ l, Grid.Rich P l → J l
  near : ∀ l j, ¬ J l → P l j → Grid.Deep P j
  far : ∀ l j, ¬ I j → P l j → Grid.Rich P l
  rows : ∀ l, ∃ j, I j ∧ P l j
  cr : ∀ m l, J m → ¬ J l → ∀ t, A.ran t l → A.b t l = m →
    ∀ n, ∃ k, n < k ∧ ∀ b, ∃ s, b < tn s ∧ A.ran s k ∧ A.b s k = m

theorem frames (h : Grid.Support P) (c : Law P q A) (nw : ¬ Grid.Wide P)
    (a : ¬ Holes A) (b : ¬ Gaps A) (n : Nat) :
    ∃ I J, Frame P A I J ∧ (∀ i, i ≤ n → I i) ∧ (∀ m, m ≤ n → J m) := by
  obtain ⟨C⟩ := pairing
  have b' : ¬ Holes (Mirror.act C A) := by
    intro u
    apply b
    intro k
    obtain ⟨m,t,v⟩ := u k
    exact ⟨m,t,Classical.byContradiction fun e => v ((Mirror.hit C m).mpr e)⟩
  obtain ⟨x,y,deep,di⟩ := Grid.narrow nw
  obtain ⟨z,w,rich,dj⟩ := Grid.narrow (Grid.transposeNarrow nw)
  obtain ⟨r,row⟩ := rowsBound h nw
  obtain ⟨I,ci,ii⟩ := closeSide c a (n+r+y+z)
  obtain ⟨J,cj,jj⟩ := closeSide (Mirror.law C c) b' (n+x+w)
  refine ⟨I,J,⟨ci,cj.1,fun m t => (Mirror.hit C m).mp (cj.2.1 m t),?_,?_,?_,?_,?_,?_⟩,
    fun i u => ii i (by omega),fun i u => jj i (by omega)⟩
  · intro j d
    have := di j d
    exact ii j (by omega)
  · intro l d
    have := dj l d
    exact jj l (by omega)
  · intro l j u
    exact deep l j (Nat.lt_of_not_ge fun v => u (jj l (by omega)))
  · intro l j u
    exact rich j l (Nat.lt_of_not_ge fun v => u (ii j (by omega)))
  · intro l
    obtain ⟨j,e,p⟩ := row l
    exact ⟨j,ii j (by omega),p⟩
  · intro m l u v t d e k
    have reach := cj.2.2 m l u v (Mirror.swapT C t)
    simp only [Mirror.act,Mirror.swapSwap] at reach
    obtain ⟨j,b,p⟩ := reach d e k
    exact ⟨j,b,(Mirror.reach C m j).mp p⟩

theorem forget (cm : Compact.Tight (prod P q A)) : HasCM (prod P q A) := by
  obtain ⟨f,h,p,_⟩ := cm
  exact ⟨f,h,p⟩

variable [Numbered G]

theorem windowIff (h : Grid.Support P) (c : Law P q A) (nw : ¬ Grid.Wide P)
    (w : Frame P A I J) : Compact.Tight (prod P q A) ↔ RawBox P q A I J := by
  refine ⟨fun t => rawNecessary I J (forget t),fun raw => ?_⟩
  have s := sparsify w.cs.1 w.bj w.near w.far w.cs.2.2 w.cr raw
  obtain ⟨W,d,r,st,rich,v,u⟩ :=
    Weave.boxStart h c nw w.cs.1 w.bj w.cs.2.1 w.hj w.di w.dj s
  have repair := Weave.boxMend h nw w.bj w.hj w.di
  refine Weave.extend ⟨h,c,st,w.cs,rich,repair,w.rows,?_⟩ v u
  obtain ⟨b,bd⟩ := w.bj
  intro n
  exact ⟨n+b+1,by omega,Weave.hitRoom (w.hj _ (fun e => by have := bd _ e; omega))⟩

theorem cofinite (h : Grid.Support P) (c : Law P q A) (a : ¬ Holes A) (b : ¬ Gaps A) :
    Compact.Tight (prod P q A) ↔ HasCM (prod P q A) := by
  refine ⟨forget,fun t => ?_⟩
  by_cases w : Grid.Wide P
  · exact Weave.wide h c w
  obtain ⟨I,J,f,_⟩ := frames h c w a b 0
  exact (windowIff h c w f).mpr (rawNecessary I J t)

theorem withoutGaps (h : Grid.Support P) (c : Law P q A)
    (nw : ¬ Grid.Wide P) (hall : Hall P A) (more : ManyR A ∨ Strict P A) :
    Compact.Tight (prod P q A) := by
  obtain ⟨I,cs,row,plans,room⟩ := Weave.horizontalPlans h c nw hall more
  obtain ⟨d,rich⟩ := deepExists (supports h) (fun e => nw (Mirror.wide.mp e))
  obtain ⟨W,st,_⟩ := stock c 0
  let r : Weave.Net G := fun _ _ _ => False
  have v : Weave.Good (prod P q A) W r :=
    ⟨⟨0,fun _ _ _ t => t.elim⟩,fun _ _ _ t => t.elim,fun _ _ _ _ _ t => t.elim,
      fun _ _ _ _ _ t => t.elim,fun _ _ _ _ _ t => t.elim⟩
  have repair : Weave.Mend P A I := by
    refine ⟨0,?_⟩
    intro m _ i g
    obtain ⟨f,p,hf⟩ := plans m
    exact ⟨f,p,hf i g⟩
  apply Weave.extend (d := d) (I := I) ⟨h,c,st,cs,rich,repair,row,room⟩ v
  refine ⟨?_,fun _ _ _ t => ?_⟩
  · intro m
    obtain ⟨f,p,_⟩ := plans m
    exact .inl ⟨f,p,fun _ _ _ _ => ⟨fun _ ⟨_,_,e⟩ => e.elim,fun _ _ _ ⟨_,_,e⟩ => e.elim⟩⟩
  obtain ⟨_,_,e⟩ := t.2.2
  exact e.elim

theorem horizontalIff (h : Grid.Support P) (c : Law P q A) (om : Gaps A) :
    Compact.Tight (prod P q A) ↔ Grid.Wide P ∨ (Hall P A ∧ (ManyR A ∨ Strict P A)) := by
  by_cases w : Grid.Wide P
  · exact ⟨fun _ => .inl w,fun _ => Weave.wide h c w⟩
  rw [or_iff_right w]
  refine ⟨fun cm => ⟨hallNecessary c w om (forget cm),?_⟩,
    fun t => withoutGaps h c w t.1 t.2⟩
  exact Classical.or_iff_not_imp_left.mpr (fun sm => strictNecessary c w sm cm)

theorem bothMissing (h : Grid.Support P) (c : Law P q A) (a : Holes A) (b : Gaps A) :
    Compact.Tight (prod P q A) ↔ Grid.Wide P := by
  refine ⟨fun t => ?_,Weave.wide h c⟩
  apply Classical.byContradiction
  intro nw
  obtain ⟨n,bd⟩ := boundedMiss nw (hallNecessary c nw b (forget t))
  obtain ⟨i,hi,u⟩ := a n
  exact Nat.not_lt_of_ge (bd i u) hi

theorem zeroAction (h : Grid.Support P) (c : Law P q A) (dead : ¬ Live A) :
    Compact.Tight (prod P q A) ↔ Grid.Wide P := by
  apply bothMissing h c
  · exact fun n => ⟨n+1,Nat.lt_succ_self _,fun ⟨t,j,d,_⟩ => dead ⟨t,j,d⟩⟩
  intro n
  refine ⟨n+1,Nat.lt_succ_self _,?_⟩
  intro t l r e
  obtain ⟨j,p⟩ := h.rows (A.b t l)
  exact dead ⟨t,j,((c.link t l j).mpr ⟨r,p⟩).1⟩

end Bi
