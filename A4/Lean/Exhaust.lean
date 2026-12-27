import Schedule

namespace Compact
open Layers Lift Lift.S
open scoped Classical
variable {G : Type}

namespace Steps

theorem finish {r : Requests G} (fixTop : Prop) (inj : Unique r)
    (sur : ∀ i x l, Taken r (mid i x l))
    (shape : ∀ i g m, (∃ j y l, r i g m = mid j y l) ∨
      (¬ fixTop ∧ ∃ t k, r i g m = top t k 0)) :
    ∃ L : S G → S G, Function.Bijective L ∧ (∀ i g m, L (mid i g m) = r i g m) ∧
      (∀ i m n, L (bot i m n) = bot i m n) ∧
      ∀ i m n, ∃ v, L (top i m n) = top i m v ∧ (fixTop → v = n) := by
  let rem := fun i m (n : Nat) => if Taken r (top i m 0) then n+1 else n
  let L : S G → S G
    | top i m n => top i m (rem i m n)
    | mid i g m => r i g m
    | bot i m n => bot i m n
  have nt (i m n) : ¬ Taken r (top i m (rem i m n)) := by
    rintro ⟨j,x,l,e⟩
    rcases shape j x l with ⟨_,_,_,p⟩|⟨_,t,k,p⟩
    · cases p.symm.trans e
    · obtain ⟨rfl,rfl,z⟩ := top.inj (p.symm.trans e)
      unfold rem at z
      rw [ite_eq_left (show Taken r (top t k 0) from ⟨j,x,l,p⟩)] at z
      omega
  have nb (i g m j u v) : r i g m ≠ bot j u v := by
    intro e
    rcases shape i g m with ⟨_,_,_,p⟩|⟨_,_,_,p⟩ <;> cases p.symm.trans e
  refine ⟨L,⟨?_,?_⟩,fun _ _ _ => rfl,fun _ _ _ => rfl,fun i m n => ⟨rem i m n,rfl,?_⟩⟩
  · intro x y e
    cases x with
    | top i m n =>
      cases y with
      | top j u v =>
        obtain ⟨rfl,rfl,h⟩ := top.inj e
        unfold rem at h
        have hv : n = v := by split at h <;> omega
        rw [hv]
      | mid j z l => exact (nt i m n ⟨j,z,l,e.symm⟩).elim
      | bot _ _ _ => cases e
    | mid i z m =>
      cases y with
      | top j u v => exact (nt j u v ⟨i,z,m,e⟩).elim
      | mid j h k =>
        obtain ⟨rfl,rfl,rfl⟩ := inj e
        rfl
      | bot _ _ _ => exact (nb _ _ _ _ _ _ e).elim
    | bot _ _ _ =>
      cases y with
      | top _ _ _ => cases e
      | mid _ _ _ => exact (nb _ _ _ _ _ _ e.symm).elim
      | bot _ _ _ => exact e
  · intro y
    cases y with
    | top i m n =>
      by_cases h : Taken r (top i m 0)
      · cases n with
        | zero =>
          obtain ⟨a,g,b,e⟩ := h
          exact ⟨mid a g b,e⟩
        | succ n => exact ⟨top i m n,by simp [L,rem,h]⟩
      · exact ⟨top i m n,by simp [L,rem,h]⟩
    | mid i x l =>
      obtain ⟨a,g,b,e⟩ := sur i x l
      exact ⟨mid a g b,e⟩
    | bot i m n => exact ⟨bot i m n,rfl⟩
  · intro w
    apply ite_eq_right
    rintro ⟨j,x,l,e⟩
    rcases shape j x l with ⟨_,_,_,p⟩|⟨u,_⟩
    · cases p.symm.trans e
    · exact u w

end Steps

variable [Grp G] {P : Nat → Nat → Prop} {a : Nat → Nat} {b : Nat → Nat → Nat}
    {q : Nat → Nat → G} {d : Nat → Nat → Nat → G}

theorem exhaust (cnt : ∃ num : G → Nat, Function.Injective num)
    (h : Grid.Support P) (link : Grid.Linked P a b) (cap : Grid.Wide P ∨ Plus P a) :
    ∃ f : S G → S G, Function.Bijective f ∧ Function.Bijective (fun x => op P a b q d x (f x)) ∧
      (∀ i m n, f (bot i m n) = bot i m n) ∧
      (Grid.Wide P → ∀ i m n, f (top i m n) = top i m n) := by
  obtain ⟨l,r,li,ri,ls,rs,pl,pr,prod⟩ := Steps.requests q d h link cap cnt
  obtain ⟨L,hl,ml,bl,tl⟩ := Steps.finish (Grid.Wide P) li ls (fun i g m =>
    (pl i g m).imp (fun h => ⟨i,h⟩) id)
  obtain ⟨R,hr,mr,br,tr⟩ := Steps.finish True ri rs (fun i g m => by
    obtain ⟨j,y,e⟩ := pr i g m
    exact .inl ⟨j,y,m,e⟩)
  have rt (i m n) : R (top i m n) = top i m n := by
    obtain ⟨v,e,h⟩ := tr i m n
    rw [e,h trivial]
  have e (z : S G) : op P a b q d (L z) (R z) = z := by
    cases z with
    | top i m n =>
      obtain ⟨v,u,_⟩ := tl i m n
      rw [u,rt]
      rfl
    | mid _ _ _ => rw [ml,mr,prod]
    | bot _ _ _ => rw [bl,br]; rfl
  let g := fun z => (hl.2 z).choose
  have lg (z) : L (g z) = z := (hl.2 z).choose_spec
  have gl (z) : g (L z) = z := hl.1 (lg _)
  have bij : Function.Bijective g :=
    ⟨fun {x y} u => (lg x).symm.trans ((congrArg L u).trans (lg y)), fun x => ⟨L x,gl x⟩⟩
  refine ⟨fun x => R (g x),⟨fun {_ _} u => bij.1 (hr.1 u),?_⟩,?_,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := hr.2 x
    exact ⟨L y,congrArg R (gl _)⟩
  · have eq : (fun x => op P a b q d x (R (g x))) = g := by
      funext x
      exact (congrArg (fun t => op P a b q d t (R (g x))) (lg x).symm).trans (e _)
    rw [eq]
    exact bij
  · intro i m n
    exact (congrArg R (hl.1 ((lg _).trans (bl i m n).symm))).trans (br _ _ _)
  · intro wide i m n
    obtain ⟨v,u,w⟩ := tl i m n
    rw [w wide] at u
    exact (congrArg R (hl.1 ((lg _).trans u.symm))).trans (rt _ _ _)

theorem horizontal [Numbered G] (h : Grid.Support P) (c : Compat P a b q d)
    (cap : Grid.Wide P ∨ Plus P a) : Tight (op P a b q d) := by
  obtain ⟨f,r,s,t,_⟩ := exhaust (q := q) (d := d) ⟨tag,tagInj⟩ h c.linked cap
  exact ⟨f,r,s,t⟩

end Compact
