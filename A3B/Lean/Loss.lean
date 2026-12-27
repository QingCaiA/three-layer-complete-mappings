import SharpSwitch
import OrbitCut

namespace Compact.Loss
open Layers Lift Lift.S Lift.Count
open scoped Classical
variable {G : Type} [Grp G] [Numbered G] {P : Nat → Nat → Prop} {a : Nat → Nat}
  {b : Nat → Nat → Nat} {q : Nat → Nat → G} {d : Nat → Nat → Nat → G}
  {f : S G → S G}

/-- Every sufficiently late slice spends every deep tagged column on a missed head.
The bound is simultaneous for all such columns and tags. -/
theorem full (nw : ¬ Grid.Wide P) (eq : Flip.Balanced P a) (c : Grid.Linked P a b)
    (hf : Function.Bijective f) (hp : Function.Bijective (fun x => op P a b q d x (f x))) :
    ∃ N, ∀ m, N < m → Grid.Gap b m ∧
      ∀ j y x, Grid.Deep P j → f x = mid j y m →
        ∃ i g, Grid.Miss a i ∧ op P a b q d x (f x) = mid i g m := by
  obtain ⟨fit,no⟩ := (Flip.balancedIff nw).mp eq
  obtain ⟨n,mi⟩ := missesBounded nw fit
  obtain ⟨L,k,deep,small⟩ := Grid.narrow nw
  have bb : ∃ r, ∀ j, Grid.Deep P j → j ≤ r :=
    ⟨k,fun j t => Nat.le_of_lt (small j t)⟩
  have hit : ∃ s, a s = k+n+1 :=
    Classical.byContradiction fun t => (by have := mi _ t; omega)
  obtain ⟨s,hs⟩ := hit
  let out := fun x => op P a b q d x (f x)
  obtain ⟨D,bd⟩ := boundBox (fun i l v => (last (out (mid i v l))).1) n L
  refine ⟨max D L,?_⟩
  intro m gt
  have gap : Grid.Gap b m := by
    intro u v e
    have t := c u v s
    rw [e,hs] at t
    have := small _ (deep m _ (by omega) t)
    omega
  refine ⟨gap,?_⟩
  let x := fun z : Nat × G => (hp.2 (mid z.1 z.2 m)).choose
  have ex (z) : out (x z) = mid z.1 z.2 m := (hp.2 _).choose_spec
  let p := fun z => head (f (x z))
  have loc (z) (t : Grid.Miss a z.1) : Grid.Deep P (p z).1 ∧
      f (x z) = mid (p z).1 (p z).2 m := by
    obtain ⟨l,v,j,w,hx,hy,h⟩ := viaGap t gap (ex z)
    have long : L < l := by
      apply Nat.lt_of_not_ge
      intro le
      have r := bd z.1 l v (mi _ t) le
      rw [← hx,ex] at r
      exact Nat.not_lt_of_ge r (show D < m by omega)
    unfold p
    rw [hy]
    exact ⟨deep l j long h,rfl⟩
  have map : Labels (Grid.Miss a) (Grid.Deep P) p := by
    refine ⟨fun z t => (loc z t).1,?_⟩
    intro z w u v e
    have t := (loc z u).2
    rw [e] at t
    have eqx := hf.1 (t.trans (loc w v).2.symm)
    have eqo := (ex z).symm.trans ((congrArg out eqx).trans (ex w))
    exact congrArg head eqo
  intro j y X h hx
  apply Classical.byContradiction
  intro neg
  apply no
  refine (cancel ⟨n,mi⟩ bb map).2 (j,y) h ?_ (a 0)
  intro z t e
  have hy := (loc z t).2
  rw [e] at hy
  have u := hf.1 (hy.trans hx.symm)
  exact neg ⟨_,_,t,u ▸ ex z⟩

omit [Numbered G] in
theorem bottomRight (hf : Function.Surjective f)
    (hp : Function.Injective (fun x => op P a b q d x (f x))) (x : S G)
    (e : op P a b q d x (f x) = Lift.base) : f x = Lift.base := by
  obtain ⟨y,r⟩ := hf Lift.base
  have hy : op P a b q d y (f y) = Lift.base := by rw [r]; cases y <;> rfl
  exact (congrArg f (hp (e.trans hy.symm))).trans r

/-- At equality a whole tail of each hit head must be lost to the infinite bottom. -/
theorem tail (nw : ¬ Grid.Wide P) (eq : Flip.Balanced P a) (c : Grid.Linked P a b)
    (hf : Function.Bijective f) (hp : Function.Bijective (fun x => op P a b q d x (f x)))
    (t : Nat) : ∃ B, ∀ l, B < l → ∀ x, oldLow (f (mid (a t) x l)) := by
  obtain ⟨N,all⟩ := full nw eq c hf hp
  obtain ⟨L,_,deep,_⟩ := Grid.narrow nw
  let out := fun x => op P a b q d x (f x)
  let pre := fun z => (hp.2 z).choose
  have right (z) : out (pre z) = z := (hp.2 _).choose_spec
  obtain ⟨B,bd⟩ := boundBox (fun i m g => (last (pre (mid i g m))).1) (a t) N
  refine ⟨max L B,?_⟩
  intro l gt x
  let X := mid (a t) x l
  have large {g m} (e : out X = mid (a t) g m) : N < m := by
    apply Nat.lt_of_not_ge
    intro le
    have u := bd _ _ g (Nat.le_refl _) le
    rw [show pre (mid (a t) g m) = X from hp.1 ((right _).trans e.symm)] at u
    change l ≤ B at u
    omega
  change oldLow (f X)
  by_cases falls : out X = Lift.base
  · rw [bottomRight hf.2 hp.1 X falls]
    rfl
  cases e : f X with
  | bot _ _ _ => rfl
  | top k u v =>
    have p : P l (a k) := by
      apply Classical.byContradiction
      intro h
      exact falls (by unfold out; rw [e]; simp [X,op,h])
    have eqo : out X = mid (a t) (x * q l (a k) * d k u v) (b u v) := by
      unfold out
      rw [e]
      simp [X,op,p]
    exact ((all _ (large eqo)).1 u v rfl).elim
  | mid j y m =>
    have p : P l j := by
      apply Classical.byContradiction
      intro h
      exact falls (by unfold out; rw [e]; simp [X,op,h])
    have eqo : out X = mid (a t) (x * q l j * y) m := by
      unfold out
      rw [e]
      simp [X,op,p]
    obtain ⟨i,g,miss,u⟩ := (all _ (large eqo)).2 j y X (deep l _ (by omega) p) e
    exact (miss ⟨t,(mid.inj (eqo.symm.trans u)).1⟩).elim

omit [Numbered G] in
theorem oldIdeal : Cut.Ideal (op P a b q d) oldLow := by
  constructor
  · intro x y h
    cases x <;> first | cases h; done | cases y <;> rfl
  · intro x y h
    cases y <;> first | cases h; done | cases x <;> rfl

omit [Numbered G] in
theorem oldId (h : Cut.Ideal (op P a b q d) oldLow) (x : Subtype oldLow) :
    Cut.inside h x x = x := by
  apply Subtype.ext
  obtain ⟨x,hx⟩ := x
  cases x <;> first | rfl | cases hx

theorem obstruction (nw : ¬ Grid.Wide P) (eq : Flip.Balanced P a)
    (sup : Grid.Support P) (comp : Compat P a b q d) :
    HasCM (op P a b q d) ∧
    HasCM (Cut.inside (oldIdeal (P := P) (a := a) (b := b) (q := q) (d := d))) ∧
    ¬ HasCM (Cut.quotient (op P a b q d) oldLow) := by
  have h := oldIdeal (P := P) (a := a) (b := b) (q := q) (d := d)
  have hi : Function.Bijective (id : Subtype (oldLow (G := G)) → _) :=
    ⟨fun {_ _} e => e,fun x => ⟨x,rfl⟩⟩
  have hg : Function.Bijective (fun x => Cut.inside h x (id x)) := by
    have z : (fun x => Cut.inside h x (id x)) = id := funext (oldId h)
    rw [z]
    exact hi
  refine ⟨?_,⟨id,hi,hg⟩,?_⟩
  · exact (Lift.classification sup comp).mpr (.inr (.inl ((Flip.balancedIff nw).mp eq).1))
  intro cm
  obtain ⟨F,hf,hp,fix⟩ := Cut.extend h hi hg (Cut.quotientIff.mp cm)
  obtain ⟨B,u⟩ := tail nw eq comp.linked hf hp 0
  let X := mid (a 0) (Grp.one : G) (B+1)
  have z : oldLow (F X) := u _ (Nat.lt_succ_self B) _
  have e : F X = X := hf.1 (fix ⟨F X,z⟩)
  rw [e] at z
  cases z

end Compact.Loss
