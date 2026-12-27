import VerticalBase

/-!
The extra slot on the right.  For each fixed suffix, all middle right
inputs must be assigned to different middle outputs.  On omitted suffixes
this assignment is onto.  At one further suffix it is still unbounded.
-/

namespace Grid
open Layers S
open scoped Classical

variable {P : Nat → Nat → Prop} {a : Nat → Nat} {b : Nat → Nat → Nat}

theorem boundOmissions (hb : ¬ Omits b) :
    ∃ d, ∀ u, (∀ m n, b m n ≠ u) → u ≤ d := by
  apply Classical.byContradiction
  intro h
  apply hb
  intro d
  apply Classical.byContradiction
  intro k
  exact h ⟨d,fun u v => Nat.le_of_not_lt fun e => k ⟨u,e,v⟩⟩

theorem imageBound (nw : ¬ Wide P) (hb : ¬ Omits b) (c : Linked P a b) :
    ∃ k, ∀ i, k < i → Miss a i := by
  obtain ⟨d,bd⟩ := boundOmissions hb
  obtain ⟨_,k,_,deep⟩ := narrow nw
  refine ⟨k,?_⟩
  rintro i hi ⟨t,rfl⟩
  have h : Deep P (a t) := by
    intro n
    have e : ∃ m r, b m r = max n d + 1 := by
      apply Classical.byContradiction
      intro u
      have := bd (max n d + 1) (fun m r eq => u ⟨m,r,eq⟩)
      omega
    obtain ⟨m,r,eq⟩ := e
    exact ⟨b m r,by omega,c m r t⟩
  have := deep _ h
  omega

theorem middleRight {f : S → S} (hf : Function.Bijective f)
    (hp : Function.Bijective (fun x => op P a b x (f x))) :
    ∃ g : Nat → Nat → Nat, (∀ u, Function.Injective (g u)) ∧
      (∀ u, (∀ s t, b s t ≠ u) → Function.Surjective (g u)) ∧
      ∀ u j, Miss a (g u j) → ∃ l,
        op P a b (mid (g u j) l) (f (mid (g u j) l)) = mid (g u j) u ∧ P l j := by
  have r (u j) : ∃ x, f x = mid j u := hf.2 _
  let x := fun u j => (r u j).choose
  have xr (u j) : f (x u j) = mid j u := (r u j).choose_spec
  have z (u j) : ∃ i, op P a b (x u j) (mid j u) = mid i u := by
    have ne : op P a b (x u j) (mid j u) ≠ base := by
      intro e
      rw [← xr] at e
      have := (forcedBottom hf.2 hp.1 _ e).symm.trans (xr u j)
      cases this
    generalize x u j = y at ne ⊢
    cases y <;> simp [op,base] at ne ⊢ <;> simp [ne]
  let g := fun u j => (z u j).choose
  have e (u j) : op P a b (x u j) (f (x u j)) = mid (g u j) u := by
    rw [xr]
    exact (z u j).choose_spec
  refine ⟨g,?_,?_,?_⟩
  · intro u j k eq
    have t := e u j
    rw [eq] at t
    have y : x u j = x u k := hp.1 (t.trans (e u k).symm)
    have v := xr u j
    rw [y,xr] at v
    exact (mid.inj v.symm).1
  · intro u absent i
    obtain ⟨y,hy⟩ := hp.2 (mid i u)
    obtain ⟨j,hj,_⟩ := preimage absent hy
    have t : x u j = y := hf.1 ((xr u j).trans hj.symm)
    have w := e u j
    rw [t] at w
    exact ⟨j,(mid.inj (w.symm.trans hy)).1⟩
  · intro u j miss
    have h : op P a b (x u j) (mid j u) = mid (g u j) u := (z u j).choose_spec
    have q : ∃ l, x u j = mid (g u j) l ∧ P l j := by
      generalize x u j = y at h ⊢
      cases y <;> simp [op,base,Miss] at h miss ⊢ <;> grind
    obtain ⟨l,t,p⟩ := q
    exact ⟨l,by rw [← t,e],p⟩

theorem escapeBoth (g : Nat → Nat) (h : Function.Injective g) (B D : Nat) :
    ∃ j, B < j ∧ D < g j := by
  let inv (i : Nat) := if t : ∃ j, g j = i then t.choose else 0
  have left (j : Nat) : inv (g j) = j := by
    have t : ∃ n, g n = g j := ⟨j,rfl⟩
    unfold inv
    rw [dite_eq_left t]
    exact h t.choose_spec
  obtain ⟨k,u⟩ := finiteBound inv D
  refine ⟨max B k + 1,by omega,?_⟩
  apply Nat.lt_of_not_ge
  intro e
  have := u _ e
  rw [left] at this
  omega

theorem transposeNarrow (nw : ¬ Wide P) :
    ¬ Wide (fun j l => P l j) := by
  intro w
  apply nw
  intro n
  obtain ⟨j,l,hj,hl,p⟩ := w n
  exact ⟨l,j,hl,hj,p⟩

theorem fewGaps (nw : ¬ Wide P) (e : Extra P b) : ¬ Omits b := by
  obtain ⟨_,k,_,small⟩ := narrow (transposeNarrow nw)
  obtain ⟨f,rich,inj⟩ := e
  obtain ⟨d,bd⟩ := finiteSlots k (Key b) (fun n => by
    obtain ⟨π,hπ,agree⟩ := extendPrefix _ f inj (n+1)
    refine ⟨π,hπ.1,fun i hi t => ?_⟩
    rw [agree i (by omega) t]
    exact small _ (rich i t))
  intro om
  obtain ⟨u,hu,h⟩ := om d
  exact Nat.not_lt_of_ge (bd u (.inl h)) hu

theorem verticalNecessary (nw : ¬ Wide P) (hb : ¬ Omits b)
    (c : Linked P a b) (cm : HasCM (op P a b)) : Extra P b := by
  obtain ⟨d,bd⟩ := boundOmissions hb
  obtain ⟨k,miss⟩ := imageBound nw hb c
  obtain ⟨B,_,deep,_⟩ := narrow (transposeNarrow nw)
  obtain ⟨f,hf,hp⟩ := cm
  obtain ⟨g,inj,onto,use⟩ := middleRight hf hp
  obtain ⟨D,bound⟩ := finiteBound (fun u => (finiteBound (g u) B).choose) d
  obtain ⟨j,hj,large⟩ := escapeBoth (g (b 0 0)) (inj _) B (max k D)
  let i := g (b 0 0) j
  have big : max k D < i := large
  have hi := miss i (by omega)
  have pre (u) (t : Key b u) : ∃ r, B < r ∧ g u r = i := by
    rcases t with gap|rfl
    · obtain ⟨r,hr⟩ := onto u gap i
      refine ⟨r,?_,hr⟩
      apply Nat.lt_of_not_ge
      intro le
      have q := Nat.le_trans ((finiteBound (g u) B).choose_spec r le) (bound u (bd u gap))
      omega
    · exact ⟨j,hj,rfl⟩
  have loc (u) : ∃ l, Key b u →
      op P a b (mid i l) (f (mid i l)) = mid i u ∧ Rich P l := by
    by_cases t : Key b u
    · obtain ⟨r,hr,w⟩ := pre u t
      have v := use u r
      rw [w] at v
      obtain ⟨l,e,p⟩ := v hi
      exact ⟨l,fun _ => ⟨e,deep r l hr p⟩⟩
    · exact ⟨0,fun h => (t h).elim⟩
  refine ⟨fun u => (loc u).choose,fun u t => ((loc u).choose_spec t).2,?_⟩
  intro u v hu hv eq
  have e := ((loc u).choose_spec hu).1
  change (loc u).choose = (loc v).choose at eq
  rw [eq] at e
  exact (mid.inj (e.symm.trans ((loc v).choose_spec hv).1)).2

end Grid
