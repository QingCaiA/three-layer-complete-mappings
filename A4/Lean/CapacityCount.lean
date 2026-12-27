import Capacity

/-!
The narrow case is just a cardinal comparison. The injection on missed
indices need not be extended outside that set in the criterion. On a
finite prefix its extension to a permutation uses finitely many swaps.
-/

namespace Grid

variable {P : Nat → Nat → Prop} {a : Nat → Nat}

def Fits (P : Nat → Nat → Prop) (a : Nat → Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ i, Miss a i → Deep P (f i)) ∧
    ∀ i j, Miss a i → Miss a j → f i = f j → i = j

theorem extendPrefix (A : Nat → Prop) (f : Nat → Nat)
    (inj : ∀ i j, A i → A j → f i = f j → i = j) (n : Nat) :
    ∃ π : Nat → Nat, Function.Bijective π ∧ ∀ i, i < n → A i → π i = f i := by
  induction n with
  | zero =>
    exact ⟨id,⟨fun {_ _} h => h, fun i => ⟨i,rfl⟩⟩,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨π,hπ,e⟩ := ih
    by_cases t : A n
    · refine ⟨fun i => swap (π n) (f n) (π i),⟨?_,?_⟩,?_⟩
      · exact fun {_ _} h => hπ.1 ((swapBij _ _).1 h)
      · intro j
        obtain ⟨k,hk⟩ := (swapBij (π n) (f n)).2 j
        obtain ⟨i,hi⟩ := hπ.2 k
        exact ⟨i,(congrArg (swap (π n) (f n)) hi).trans hk⟩
      · intro i hi ti
        by_cases q : i = n
        · simp [q,swap]
        have ei := e i (by omega) ti
        have u : π i ≠ π n := fun h => q (hπ.1 h)
        have v : π i ≠ f n := fun h => q (inj i n ti t (ei.symm.trans h))
        simp only [swap,ite_eq_right u,ite_eq_right v]
        exact ei
    · refine ⟨π,hπ,fun i hi ti => e i ?_ ti⟩
      have : i ≠ n := fun q => t (q ▸ ti)
      omega

theorem capacityIff : Capacity P a ↔ Wide P ∨ Fits P a := by
  constructor
  · rintro (w|⟨π,hπ,h⟩)
    · exact .inl w
    · exact .inr ⟨π,h,fun _ _ _ _ e => hπ.1 e⟩
  · rintro (w|⟨f,h,inj⟩)
    · exact .inl w
    by_cases w : Wide P
    · exact .inl w
    obtain ⟨_,k,_,small⟩ := narrow w
    obtain ⟨n,b⟩ := finiteSlots k (Miss a) (fun n => by
      obtain ⟨π,hπ,e⟩ := extendPrefix _ f inj (n+1)
      refine ⟨π,hπ.1,fun i hi t => ?_⟩
      rw [e i (by omega) t]
      exact small _ (h i t))
    obtain ⟨π,hπ,e⟩ := extendPrefix _ f inj (n+1)
    refine .inr ⟨π,hπ,fun i t => ?_⟩
    rw [e i (Nat.lt_succ_of_le (b i t)) t]
    exact h i t

/-- A full zeroth row and exactly k full columns. -/
def Cross (k l j : Nat) : Prop := l = 0 ∨ j < k

def shift (m t : Nat) := t + m

theorem crossSupport {k : Nat} (hk : 0 < k) : Support (Cross k) :=
  ⟨fun _ => ⟨0,.inl rfl⟩, fun _ => ⟨0,.inr hk⟩⟩

theorem crossNarrow (k : Nat) : ¬ Wide (Cross k) := by
  intro h
  obtain ⟨l,j,hl,hj,p⟩ := h k
  unfold Cross at p
  omega

theorem crossDeep (k j : Nat) : Deep (Cross k) j ↔ j < k := by
  constructor
  · intro h
    obtain ⟨l,hl,p⟩ := h 0
    exact p.resolve_left (Nat.ne_of_gt hl)
  · exact fun h n => ⟨n+1,Nat.lt_succ_self _,.inr h⟩

theorem shiftMiss (m i : Nat) : Miss (shift m) i ↔ i < m := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge fun e => h ⟨i-m,Nat.sub_add_cancel e⟩
  · rintro h ⟨t,e⟩
    unfold shift at e
    omega

theorem sizeBound (m k : Nat) (f : Nat → Nat)
    (small : ∀ i, i < m → f i < k)
    (inj : ∀ i j, i < m → j < m → f i = f j → i = j) : m ≤ k := by
  induction m generalizing k f with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have fm := small m (Nat.lt_succ_self _)
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ fm)
    | succ k =>
      apply Nat.succ_le_succ
      refine ih k (fun i => swap (f m) k (f i)) ?_ ?_
      · intro i hi
        have fi := small i (by omega)
        have ne : f i ≠ f m := fun h => Nat.ne_of_lt hi (inj i m (by omega) (by omega) h)
        simp only [swap,ite_eq_right ne]
        split <;> omega
      · exact fun i j u v h => inj i j (by omega) (by omega) ((swapBij _ _).1 h)

theorem threshold (k m : Nat) : Capacity (Cross k) (shift m) ↔ m ≤ k := by
  constructor
  · intro h
    obtain ⟨f,u,v⟩ := (capacityIff.mp h).resolve_left (crossNarrow k)
    exact sizeBound m k f
      (fun i t => (crossDeep k _).mp (u i ((shiftMiss m i).mpr t)))
      (fun i j p q => v i j ((shiftMiss m i).mpr p) ((shiftMiss m j).mpr q))
  · intro h
    refine .inr ⟨id,⟨fun {_ _} e => e,fun i => ⟨i,rfl⟩⟩,fun i t => ?_⟩
    exact (crossDeep k i).mpr (Nat.lt_of_lt_of_le ((shiftMiss m i).mp t) h)

theorem crossId : Capacity (Cross 1) id :=
  (threshold 1 0).mpr (Nat.zero_le _)

theorem crossZero : ¬ Capacity (Cross 1) (fun _ => 0) := by
  intro h
  obtain ⟨f,u,v⟩ := (capacityIff.mp h).resolve_left (crossNarrow 1)
  have miss (i) (hi : 0 < i) : Miss (fun _ => 0) i :=
    fun ⟨_,e⟩ => Nat.ne_of_gt hi e.symm
  have p := miss 1 (by omega)
  have q := miss 2 (by omega)
  have s := (crossDeep 1 _).mp (u 1 p)
  have t := (crossDeep 1 _).mp (u 2 q)
  have := v 1 2 p q (by omega)
  omega

theorem crossSucc : Capacity (Cross 1) Nat.succ :=
  (threshold 1 1).mpr (Nat.le_refl _)

theorem crossTwo : ¬ Capacity (Cross 1) (fun t => t+2) :=
  fun h => Nat.not_succ_le_self _ ((threshold 1 2).mp h)

end Grid
