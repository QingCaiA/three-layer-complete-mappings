import Cancel

namespace Lift
open Layers S
open scoped Classical
namespace Count

variable {G : Type} [Grp G]
variable {P : Nat → Nat → Prop} {a : Nat → Nat} {b : Nat → Nat → Nat}
variable {q : Nat → Nat → G} {d : Nat → Nat → Nat → G}

def head : S G → Nat × G
  | mid i g _ => (i,g)
  | _ => (0,Grp.one)

def last : S G → Nat × G
  | mid _ g l => (l,g)
  | _ => (0,Grp.one)

theorem viaGap {i m : Nat} {g : G} {x y : S G}
    (mi : Grid.Miss a i) (gap : Grid.Gap b m) (e : op P a b q d x y = mid i g m) :
    ∃ l v j w, x = mid i v l ∧ y = mid j w m ∧ P l j := by
  cases x <;> cases y <;> simp [op,base,Grid.Miss,Grid.Gap] at mi gap e ⊢ <;> grind

theorem viaRight {j m : Nat} {w : G} {x : S G}
    (e : op P a b q d x (mid j w m) ≠ base) :
    ∃ i g, op P a b q d x (mid j w m) = mid i g m ∧
      (Grid.Miss a i → ∃ l v, x = mid i v l ∧ P l j) := by
  cases x <;> simp [op,base,Grid.Miss] at e ⊢ <;> simp [e]

theorem noFall {f : S G → S G} (hf : Function.Surjective f)
    (hp : Function.Injective (fun x => op P a b q d x (f x)))
    {x : S G} {j m : Nat} {w : G} (h : f x = mid j w m) :
    op P a b q d x (mid j w m) ≠ base := by
  intro e
  obtain ⟨y,r⟩ := hf base
  have hy : op P a b q d y (f y) = base := by rw [r]; cases y <;> rfl
  rw [← h] at e
  have z := h.symm.trans ((congrArg f (hp (e.trans hy.symm))).trans r)
  cases z

theorem prefixes {A B : Nat → Prop} (bb : ∃ k, ∀ j, B j → j ≤ k)
    (h : ∀ n, FitsIn (fun i => i ≤ n ∧ A i) B) : FitsIn A B := by
  obtain ⟨k,hk⟩ := bb
  obtain ⟨n,hn⟩ := Grid.finiteSlots (k+1) A (fun n => by
    obtain ⟨f,into,inj⟩ := h n
    obtain ⟨π,hπ,e⟩ := Grid.extendPrefix _ f inj (n+1)
    refine ⟨π,hπ.1,fun i hi t => ?_⟩
    rw [e i (Nat.lt_succ_of_le hi) ⟨hi,t⟩]
    exact Nat.lt_succ_of_le (hk _ (into i ⟨hi,t⟩)))
  obtain ⟨f,into,inj⟩ := h n
  exact ⟨f,fun i t => into i ⟨hn i t,t⟩,
    fun i j s t => inj i j ⟨hn i s,s⟩ ⟨hn j t,t⟩⟩

variable [Numbered G]

/-- A gap outside the image of all short left cells on the finite prefix
forces an injection of the entire prefix of missed rows, with every tag. -/
theorem horizontal (nw : ¬ Grid.Wide P) (om : Grid.Omits b)
    (cm : HasCM (op P a b q d)) : Grid.Fits P a := by
  obtain ⟨L,k,deep,small⟩ := Grid.narrow nw
  have bb : ∃ r, ∀ j, Grid.Deep P j → j ≤ r :=
    ⟨k,fun j t => Nat.le_of_lt (small j t)⟩
  obtain ⟨f,hf,hp⟩ := cm
  let out := fun x => op P a b q d x (f x)
  apply prefixes bb
  intro n
  obtain ⟨D,bd⟩ := boundBox (fun i l v => (last (out (mid i v l))).1) n L
  obtain ⟨m,gt,gap⟩ := om D
  let A := fun i => i ≤ n ∧ Grid.Miss a i
  let x := fun z : Nat × G => (hp.2 (mid z.1 z.2 m)).choose
  have ex (z) : out (x z) = mid z.1 z.2 m := (hp.2 _).choose_spec
  let p := fun z => head (f (x z))
  have loc (z) (t : A z.1) : Grid.Deep P (p z).1 ∧
      f (x z) = mid (p z).1 (p z).2 m := by
    obtain ⟨l,v,j,w,hx,hy,h⟩ := viaGap t.2 gap (ex z)
    have long : L < l := by
      apply Nat.lt_of_not_ge
      intro le
      have r := bd z.1 l v t.1 le
      rw [← hx,ex] at r
      exact Nat.not_lt_of_ge r gt
    unfold p
    rw [hy]
    exact ⟨deep l j long h,rfl⟩
  have map : Labels A (Grid.Deep P) p := by
    refine ⟨fun z t => (loc z t).1,?_⟩
    intro z w u v eq
    have e := (loc z u).2
    rw [eq] at e
    have eqx := hf.1 (e.trans (loc w v).2.symm)
    have eqo := (ex z).symm.trans ((congrArg out eqx).trans (ex w))
    exact congrArg head eqo
  exact (cancel ⟨n,fun _ h => h.1⟩ bb map).1

/-- At the hit suffix b 0 0 one may force both a large right column and
a large output row. This consumes an additional labelled left cell at i. -/
theorem extraCell {f : S G → S G} (hf : Function.Bijective f)
    (hp : Function.Bijective (fun x => op P a b q d x (f x)))
    (B D : Nat) (miss : ∀ i, D < i → Grid.Miss a i)
    (up : ∀ j l, B < j → P l j → Grid.Rich P l) :
    ∃ i l v g, D < i ∧ Grid.Rich P l ∧
      op P a b q d (mid i v l) (f (mid i v l)) = mid i g (b 0 0) := by
  let pre := fun z => (hp.2 z).choose
  have out (z) : op P a b q d (pre z) (f (pre z)) = z := (hp.2 z).choose_spec
  obtain ⟨C,bd⟩ := boundBox (fun i m g => (head (f (pre (mid i g m)))).1) D (b 0 0)
  let j := max B C + 1
  obtain ⟨x,hx⟩ := hf.2 (mid j Grp.one (b 0 0))
  obtain ⟨i,g,e,u⟩ := viaRight (noFall hf.2 hp.1 hx)
  rw [← hx] at e
  have large : D < i := by
    apply Nat.lt_of_not_ge
    intro le
    have t := bd i (b 0 0) g le (Nat.le_refl _)
    have z := hp.1 ((out _).trans e.symm)
    rw [z,hx] at t
    change j ≤ C at t
    unfold j at t
    omega
  obtain ⟨l,v,rfl,h⟩ := u (miss i large)
  exact ⟨i,l,v,g,large,up j l (by unfold j; omega) h,e⟩

/-- For the same i, all tags at all missed suffixes have long right
columns. Their left cells are rich and avoid the extra cell. -/
theorem vertical (nw : ¬ Grid.Wide P) (hb : ¬ Grid.Omits b)
    (c : Grid.Linked P a b) (cm : HasCM (op P a b q d)) : Grid.Extra P b := by
  obtain ⟨r,gaps⟩ := Grid.boundOmissions hb
  obtain ⟨k,miss⟩ := Grid.imageBound nw hb c
  obtain ⟨B,K,rich,small⟩ := Grid.narrow (Grid.transposeNarrow nw)
  have bb : ∃ u, ∀ l, Grid.Rich P l → l ≤ u :=
    ⟨K,fun l t => Nat.le_of_lt (small l t)⟩
  obtain ⟨f,hf,hp⟩ := cm
  let out := fun x => op P a b q d x (f x)
  let pre := fun y => (hf.2 y).choose
  have right (y) : f (pre y) = y := (hf.2 y).choose_spec
  obtain ⟨D,bd⟩ := boundBox (fun j m w => (head (out (pre (mid j w m)))).1) B r
  obtain ⟨i,L,V,g,large,hL,spare⟩ :=
    extraCell hf hp B (max k D) (fun a ha => miss a (by omega)) rich
  have mi := miss i (by omega)
  let x := fun z : Nat × G => (hp.2 (mid i z.2 z.1)).choose
  have ex (z) : out (x z) = mid i z.2 z.1 := (hp.2 _).choose_spec
  let p := fun z => last (x z)
  have loc (z : Nat × G) (t : Grid.Gap b z.1) :
      Grid.Rich P (p z).1 ∧ x z = mid i (p z).2 (p z).1 := by
    obtain ⟨l,v,j,w,hx,hy,h⟩ := viaGap mi t (ex z)
    have long : B < j := by
      apply Nat.lt_of_not_ge
      intro le
      have u := bd j z.1 w le (gaps z.1 t)
      have eq := hf.1 ((right _).trans hy.symm)
      rw [eq,ex] at u
      change i ≤ D at u
      omega
    unfold p
    rw [hx]
    exact ⟨rich j l long h,rfl⟩
  have map : Labels (Grid.Gap b) (Grid.Rich P) p := by
    refine ⟨fun z t => (loc z t).1,?_⟩
    intro z w u v eq
    have e := (loc z u).2
    rw [eq] at e
    have eqo := (ex z).symm.trans ((congrArg out (e.trans (loc w v).2.symm)).trans (ex w))
    exact congrArg last eqo
  have fresh (z : Nat × G) (t : Grid.Gap b z.1) : p z ≠ (L,V) := by
    intro h
    have e := (loc z t).2
    rw [h] at e
    have bad := (ex z).symm.trans ((congrArg out e).trans spare)
    exact t 0 0 (mid.inj bad.symm).2.2
  exact (cancel ⟨r,gaps⟩ bb map).2 (L,V) hL fresh (b 0 0)

end Count

theorem necessary {G : Type} [Grp G] [Numbered G]
    {P : Nat → Nat → Prop} {a : Nat → Nat} {b : Nat → Nat → Nat}
    {q : Nat → Nat → G} {d : Nat → Nat → Nat → G}
    (c : Grid.Linked P a b) (cm : HasCM (op P a b q d)) :
    Grid.Wide P ∨ Grid.Fits P a ∨ Grid.Extra P b := by
  by_cases w : Grid.Wide P
  · exact .inl w
  by_cases om : Grid.Omits b
  · exact .inr (.inl (Count.horizontal w om cm))
  exact .inr (.inr (Count.vertical w om c cm))

end Lift
