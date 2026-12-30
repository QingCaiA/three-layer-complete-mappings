import Tags
import Completion

namespace Lift
open Layers S
open scoped Classical

variable {G : Type} [Grp G] [Numbered G] {P : Nat → Nat → Prop} {a : Nat → Nat}
  {b : Nat → Nat → Nat} {q : Nat → Nat → G} {d : Nat → Nat → Nat → G} {E : TGraph G}

namespace Tags

/- The finite bound applies to the labels used by all tags at the same i.
   There is at most one exceptional output at each i. -/
theorem boundRows (hb : ¬ Grid.Omits b) (v : TVertical P b q E) (i : Nat) :
    ∃ B, ∀ ⦃g m j y l x⦄, E i g m j y l x → l ≤ B := by
  obtain ⟨r,br⟩ := Grid.boundOmissions hb
  have one (n m : Nat) : ∃ N, ∀ ⦃g j y l x⦄, tag g = n → E i g m j y l x → l ≤ N := by
    by_cases z : ∃ g j y l x, tag g = n ∧ E i g m j y l x
    · obtain ⟨g,j,y,l,x,t,p⟩ := z
      refine ⟨l,?_⟩
      intro f k w s u e a
      have he := tagInj (e.trans t.symm)
      subst f
      exact Nat.le_of_eq (v.row a p).2.2.1
    · exact ⟨0,fun g j y l x e a => (z ⟨g,j,y,l,x,e,a⟩).elim⟩
  have small (n : Nat) := Grid.finiteBound (fun m => (one n m).choose) r
  obtain ⟨w,hw⟩ := Grid.finiteBound (fun n => (small n).choose) (Numbered.size G)
  have gaps {g m j y l x} (p : E i g m j y l x) (hg : Grid.Gap b m) : l ≤ w := by
    have t := (one (tag g) m).choose_spec rfl p
    have s := (small (tag g)).choose_spec m (br m hg)
    exact Nat.le_trans (Nat.le_trans t s) (hw (tag g) (Nat.le_of_lt (tagLt g)))
  by_cases h : ∃ g m j y l x, E i g m j y l x ∧ ¬ Grid.Gap b m
  · obtain ⟨g,m,j,y,l,x,p,u⟩ := h
    refine ⟨max w l,?_⟩
    intro f t k z s b' a'
    by_cases ht : Grid.Gap b t
    · exact Nat.le_trans (gaps a' ht) (Nat.le_max_left _ _)
    obtain ⟨rfl,rfl⟩ := v.rare a' p ht u
    exact Nat.le_trans (Nat.le_of_eq (v.row a' p).2.2.1) (Nat.le_max_right _ _)
  · exact ⟨w,fun g m j y l x p =>
      gaps p (Classical.byContradiction fun t => h ⟨g,m,j,y,l,x,p,t⟩)⟩

/- Every unused output has suffix in the image of b. Its left row
   can also be chosen in that image by going above the finite bound.
   The two encodings separate left rows and even right top indices. -/
theorem choices (c : Grid.Linked P a b) (hb : ¬ Grid.Omits b) (v : TVertical P b q E)
    (d : Nat → Nat → Nat → G) :
    ∃ B : Nat → Nat, (∀ ⦃i g m j y l x⦄, E i g m j y l x → l ≤ B i) ∧
    ∃ L R : Requests G, (∀ i g m, op P a b q d (L i g m) (R i g m) = mid i g m) ∧
      ∀ i g m, (∃ j y l x, E i g m j y l x ∧ L i g m = mid i x l ∧ R i g m = mid j y m) ∨
        ((¬ ∃ j y l x, E i g m j y l x) ∧ ∃ s t x, b s t = m ∧
          L i g m = mid i x (B i + code (tag g,m) + 1) ∧
          R i g m = top (2*code (i,tag g)) s t) := by
  obtain ⟨r,hr⟩ := Grid.cofinalImage hb
  let B := fun i => max r (boundRows hb v i).choose
  have ex (i g m) : ∃ p : S G × S G, op P a b q d p.1 p.2 = mid i g m ∧
      ((∃ j y l x, E i g m j y l x ∧ p.1 = mid i x l ∧ p.2 = mid j y m) ∨
        ((¬ ∃ j y l x, E i g m j y l x) ∧ ∃ s t x, b s t = m ∧
          p.1 = mid i x (B i + code (tag g,m) + 1) ∧
          p.2 = top (2*code (i,tag g)) s t)) := by
    by_cases hit : ∃ j y l x, E i g m j y l x
    · obtain ⟨j,y,l,x,p⟩ := hit
      obtain ⟨ok,prod⟩ := v.ok p
      exact ⟨(mid i x l,mid j y m),by simp [op,ok,prod],.inl ⟨j,y,l,x,p,rfl,rfl⟩⟩
    · have im : ∃ s t, b s t = m := by
        apply Classical.byContradiction
        intro no
        exact hit (v.gap i g m fun s t k => no ⟨s,t,k⟩)
      obtain ⟨s,t,k⟩ := im
      let l := B i + code (tag g,m) + 1
      let z := 2*code (i,tag g)
      obtain ⟨f,w,e⟩ := hr l (by unfold l B; omega)
      have p := c f w z
      rw [e] at p
      let x := g * Grp.inv (q l (a z) * d z s t)
      refine ⟨(mid i x l,top z s t),?_,.inr ⟨hit,s,t,x,k,rfl,rfl⟩⟩
      have solve : x * q l (a z) * d z s t = g := by
        unfold x
        rw [Grp.assoc _ (q l (a z)),Grp.assoc,Grp.inv_mul,Grp.mul_one]
      simp [op,p,solve,k]
  exact ⟨B,fun i _ _ _ _ _ _ p =>
      Nat.le_trans ((boundRows hb v i).choose_spec p) (Nat.le_max_right _ _),
    fun i g m => (ex i g m).choose.1,fun i g m => (ex i g m).choose.2,
    fun i g m => (ex i g m).choose_spec.1,fun i g m => (ex i g m).choose_spec.2⟩

end Tags

theorem verticalPairs (c : Grid.Linked P a b) (hb : ¬ Grid.Omits b)
    (v : TVertical P b q E) (d : Nat → Nat → Nat → G) :
    ∃ L R : Requests G, Unique L ∧ LeftShape L ∧ Unique R ∧ RightShape R ∧
      (∀ j y m, Taken R (mid j y m)) ∧
      (∀ i g m, op P a b q d (L i g m) (R i g m) = mid i g m) := by
  obtain ⟨B,bd,L,R,prod,w⟩ := Tags.choices c hb v d
  refine ⟨L,R,?_,?_,?_,?_,?_,prod⟩
  · intro i g m j h n eq
    rcases w i g m with ⟨k,y,l,x,p,el,_⟩ | ⟨_,s,t,x,_,el,_⟩ <;>
      rcases w j h n with ⟨k',y',l',x',p',el',_⟩ | ⟨_,s',t',x',_,el',_⟩ <;>
        simp only [el,el',S.mid.injEq] at eq
    · obtain ⟨rfl,rfl,rfl⟩ := eq
      exact ⟨rfl,v.lab p p'⟩
    · obtain ⟨rfl,_,_⟩ := eq
      have := bd p
      omega
    · obtain ⟨rfl,_,_⟩ := eq
      have := bd p'
      omega
    · obtain ⟨rfl,_,e⟩ := eq
      have k := codeInjective (show code (tag g,m) = code (tag h,n) by omega)
      exact ⟨rfl,tagInj (congrArg Prod.fst k),congrArg Prod.snd k⟩
  · intro i g m
    rcases w i g m with ⟨j,y,l,x,_,el,_⟩ | ⟨_,s,t,x,_,el,_⟩
    · exact .inr ⟨x,l,el⟩
    · exact .inr ⟨x,_,el⟩
  · intro i g m j h n eq
    rcases w i g m with ⟨k,y,l,x,p,_,er⟩ | ⟨_,s,t,x,bm,_,er⟩ <;>
      rcases w j h n with ⟨k',y',l',x',p',_,er'⟩ | ⟨_,s',t',x',bn,_,er'⟩ <;>
        simp [er,er'] at eq
    · obtain ⟨rfl,rfl,rfl⟩ := eq
      exact ⟨(v.col p p').1,(v.col p p').2,rfl⟩
    · obtain ⟨e,rfl,rfl⟩ := eq
      have k := codeInjective (show code (i,tag g) = code (j,tag h) by omega)
      exact ⟨congrArg Prod.fst k,tagInj (congrArg Prod.snd k),bm.symm.trans bn⟩
  · intro i g m
    rcases w i g m with ⟨j,y,l,x,_,_,er⟩ | ⟨_,s,t,x,_,_,er⟩
    · exact .inr ⟨j,y,er⟩
    · exact .inl ⟨_,s,t,er⟩
  · intro j y m
    obtain ⟨i,g,l,x,p⟩ := v.allCol j y m
    refine ⟨i,g,m,?_⟩
    rcases w i g m with ⟨k,z,r,w,t,_,er⟩ | ⟨bad,_⟩
    · exact er.trans (by rw [(v.row t p).1,(v.row t p).2.1])
    · exact False.elim (bad ⟨j,y,l,x,p⟩)

theorem vertical (h : Grid.Support P) (c : Compat P a b q d) (hb : ¬ Grid.Omits b)
    (e : Grid.Extra P b) : HasCM (op P a b q d) := by
  obtain ⟨E,v⟩ := tagRoute q h e
  obtain ⟨L,R,li,ls,ri,rs,sur,prod⟩ := verticalPairs c.linked hb v d
  exact complete ⟨tag,tagInj⟩ li ls ri rs sur prod

end Lift
