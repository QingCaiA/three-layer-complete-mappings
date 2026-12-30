import Grid

namespace Grid

/-- Escape from every finite union of rows and columns. -/
def Wide (P : Nat → Nat → Prop) : Prop :=
  ∀ n : Nat, ∃ l j, n < l ∧ n < j ∧ P l j

/-- A column with infinitely many incident rows. -/
def Deep (P : Nat → Nat → Prop) (j : Nat) : Prop :=
  ∀ n : Nat, ∃ l, n < l ∧ P l j

def Miss (a : Nat → Nat) (i : Nat) : Prop := ¬ ∃ t, a t = i

/-- The permutation labels the middle columns. It is just on the index set. -/
def Capacity (P : Nat → Nat → Prop) (a : Nat → Nat) : Prop :=
  Wide P ∨ ∃ π : Nat → Nat, Function.Bijective π ∧ ∀ i, Miss a i → Deep P (π i)

variable {P : Nat → Nat → Prop} {a : Nat → Nat}

theorem finiteBound (f : Nat → Nat) (n : Nat) : ∃ b, ∀ i, i ≤ n → f i ≤ b := by
  induction n with
  | zero => exact ⟨f 0,fun i h => by have : i = 0 := by omega
                                     rw [this]; exact Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨max b (f (n+1)),fun i le => ?_⟩
    by_cases k : i = n+1
    · rw [k]; exact Nat.le_max_right _ _
    · exact Nat.le_trans (h i (by omega)) (Nat.le_max_left _ _)

def swap (p q i : Nat) := if i = p then q else if i = q then p else i

theorem swapBij (p q : Nat) : Function.Bijective (swap p q) := by
  have e (i) : swap p q (swap p q i) = i := by unfold swap; grind
  refine ⟨fun {i j} h => ?_,fun i => ⟨_,e i⟩⟩
  exact (e i).symm.trans ((congrArg (swap p q) h).trans (e j))

/-- Uniform finite bounds on all initial segments give a finite set. -/
theorem finiteSlots (k : Nat) (A : Nat → Prop)
    (h : ∀ n : Nat, ∃ π : Nat → Nat, Function.Injective π ∧
      ∀ i, i ≤ n → A i → π i < k) : ∃ n, ∀ i, A i → i ≤ n := by
  induction k generalizing A with
  | zero =>
    refine ⟨0,fun i hi => ?_⟩
    obtain ⟨_,_,q⟩ := h i
    exact False.elim (Nat.not_lt_zero _ (q i (Nat.le_refl _) hi))
  | succ k ih =>
    by_cases e : ∃ i, A i
    · obtain ⟨r,hr⟩ := e
      have t (n : Nat) : ∃ π : Nat → Nat, Function.Injective π ∧
          ∀ i, i ≤ n → (A i ∧ i ≠ r) → π i < k := by
        obtain ⟨π,inj,b⟩ := h (max n r)
        refine ⟨fun i => swap (π r) k (π i),fun {_ _} z => inj ((swapBij _ _).1 z),?_⟩
        rintro i hi ⟨u,v⟩
        have ne : π i ≠ π r := fun eq => v (inj eq)
        have br := b r (Nat.le_max_right _ _) hr
        have bi := b i (Nat.le_trans hi (Nat.le_max_left _ _)) u
        simp only [swap,ite_eq_right ne]
        split <;> omega
      obtain ⟨n,b⟩ := ih _ t
      refine ⟨max n r,fun i hi => ?_⟩
      by_cases z : i = r
      · omega
      · exact Nat.le_trans (b i ⟨hi,z⟩) (Nat.le_max_left _ _)
    · exact ⟨0,fun i hi => False.elim (e ⟨i,hi⟩)⟩

/-- Outside a finite row prefix every incident column must be deep,
and the deep columns themselves lie in a fixed finite prefix. -/
theorem narrow (h : ¬ Wide P) : ∃ b k : Nat,
    (∀ l j, b < l → P l j → Deep P j) ∧ (∀ j, Deep P j → j < k) := by
  classical
  have ex : ∃ n, ∀ l j, n < l → P l j → j ≤ n := by
    apply Classical.byContradiction
    intro no
    apply h
    intro n
    apply Classical.byContradiction
    intro z
    exact no ⟨n,fun l j hl p => Nat.le_of_not_lt fun hj => z ⟨l,j,hl,hj,p⟩⟩
  obtain ⟨n,u⟩ := ex
  have ex' (j) : ∃ d, ∀ l, d < l → P l j → Deep P j := by
    by_cases a : Deep P j
    · exact ⟨0,fun _ _ _ => a⟩
    · apply Classical.byContradiction
      intro no
      apply a
      intro d
      apply Classical.byContradiction
      intro z
      exact no ⟨d,fun l hl p => False.elim (z ⟨l,hl,p⟩)⟩
  obtain ⟨d,hd⟩ := finiteBound (fun j => (ex' j).choose) n
  refine ⟨max n d,n+1,fun l j hl p => ?_,fun j hj => ?_⟩
  · have ub := hd j (u l j (by omega) p)
    exact (ex' j).choose_spec l (by omega) p
  · obtain ⟨l,hl,p⟩ := hj n
    exact Nat.lt_succ_of_le (u l j hl p)

variable {b : Nat → Nat → Nat}
open Layers S
open scoped Classical

/-- Every product of omitted middle suffix m uses a column of that suffix. -/
theorem preimage {x y : S} {i m : Nat} (hm : ∀ s n, b s n ≠ m)
    (z : op P a b x y = mid i m) :
    ∃ j, y = mid j m ∧ (Miss a i → ∃ l, x = mid i l ∧ P l j) := by
  cases x <;> cases y <;> simp [op,base,Miss] at z ⊢ <;> grind

theorem forcedBottom {f : S → S} (hf : Function.Surjective f)
    (hp : Function.Injective (fun x => op P a b x (f x))) (x : S)
    (e : op P a b x (f x) = base) : f x = base := by
  obtain ⟨y,hy⟩ := hf base
  have h : op P a b y (f y) = base := by rw [hy]; cases y <;> rfl
  exact (congrArg f (hp (e.trans h.symm))).trans hy

/-- At every omitted suffix a complete mapping induces a genuine permutation. -/
theorem slice {f : S → S} (hf : Function.Bijective f)
    (hp : Function.Bijective (fun x => op P a b x (f x))) (m : Nat) (hm : ∀ s n, b s n ≠ m) :
    ∃ π : Nat → Nat, Function.Bijective π ∧ ∀ i, Miss a i →
       ∃ l, op P a b (mid i l) (f (mid i l)) = mid i m ∧ P l (π i) := by
  have r (i) : ∃ x, op P a b x (f x) = mid i m := hp.2 _
  let x := fun i => (r i).choose
  have hr (i) : op P a b (x i) (f (x i)) = mid i m := (r i).choose_spec
  let π := fun i => (preimage hm (hr i)).choose
  have col (i) : f (x i) = mid (π i) m := (preimage hm (hr i)).choose_spec.1
  refine ⟨π,⟨?_,?_⟩,?_⟩
  · intro i j eq
    have e := col i
    rw [eq] at e
    have t := hf.1 (e.trans (col j).symm)
    have u := hr i
    rw [t,hr] at u
    exact (mid.inj u.symm).1
  · intro j
    obtain ⟨y,e⟩ := hf.2 (mid j m)
    have ne : op P a b y (mid j m) ≠ base := by
      intro d
      rw [← e] at d
      have b := (forcedBottom hf.2 hp.1 y d).symm.trans e
      cases b
    have ex : ∃ i, op P a b y (mid j m) = mid i m := by
      cases y <;> simp [op,base] at ne ⊢ <;> grind
    obtain ⟨i,hi⟩ := ex
    rw [← e] at hi
    have eq : x i = y := hp.1 ((hr i).trans hi.symm)
    exact ⟨i,(mid.inj ((col i).symm.trans ((congrArg f eq).trans e))).1⟩
  · intro i miss
    obtain ⟨l,e,p⟩ := (preimage hm (hr i)).choose_spec.2 miss
    exact ⟨l,by rw [← e,hr],p⟩

def suffix : S → Nat
  | mid _ m => m
  | top .. => 0
  | bot .. => 0

theorem necessary (om : Omits b) (h : HasCM (op P a b)) : Capacity P a := by
  classical
  by_cases w : Wide P
  · exact .inl w
  obtain ⟨bound,k,deep,small⟩ := narrow w
  obtain ⟨f,hf,hp⟩ := h
  have part (n : Nat) : ∃ π, Function.Bijective π ∧ ∀ i, i ≤ n → Miss a i → Deep P (π i) := by
    let g := fun i l => suffix (op P a b (mid i l) (f (mid i l)))
    obtain ⟨d,hd⟩ := finiteBound (fun i => (finiteBound (g i) bound).choose) n
    obtain ⟨m,gt,hm⟩ := om d
    obtain ⟨π,bij,use⟩ := slice hf hp m hm
    refine ⟨π,bij,fun i hi miss => ?_⟩
    obtain ⟨l,e,p⟩ := use i miss
    apply deep l _ _ p
    apply Nat.lt_of_not_ge
    intro le
    have bd := Nat.le_trans ((finiteBound (g i) bound).choose_spec l le) (hd i hi)
    have bad : g i l = m := by unfold g; rw [e]; rfl
    omega
  obtain ⟨n,bnd⟩ := finiteSlots k (Miss a) (fun n => by
    obtain ⟨π,bij,t⟩ := part n
    exact ⟨π,bij.1,fun i hi miss => small _ (t i hi miss)⟩)
  obtain ⟨π,bij,t⟩ := part n
  exact .inr ⟨π,bij,fun i hi => t i (bnd i hi) hi⟩

end Grid
