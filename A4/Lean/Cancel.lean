import Model

/- Cancel a finite nonempty label space. One unused labelled cell already
forces one whole extra unlabelled cell. No structure on the labels is used. -/
namespace Lift
namespace Count
open scoped Classical

variable {G : Type}

def FitsIn (A B : Nat → Prop) : Prop :=
  ∃ f : Nat → Nat, (∀ i, A i → B (f i)) ∧ ∀ i j, A i → A j → f i = f j → i = j

theorem enumerate {A : Nat → Prop} (bound : ∃ n, ∀ i, A i → i ≤ n) :
    ∃ X : List Nat, X.Nodup ∧ ∀ i, i ∈ X ↔ A i := by
  obtain ⟨n,h⟩ := bound
  refine ⟨(List.range (n+1)).filter (fun i => decide (A i)),
    List.Pairwise.filter _ List.nodup_range,?_⟩
  intro i
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun t => t.2,fun a => ⟨Nat.lt_succ_of_le (h i a),a⟩⟩

theorem realize {A B : Nat → Prop} {X Y : List Nat}
    (x : ∀ i, i ∈ X ↔ A i) (y : ∀ i, i ∈ Y ↔ B i)
    (nd : Y.Nodup) (le : X.length ≤ Y.length) : FitsIn A B := by
  let f := fun i => if h : X.idxOf i < Y.length then Y[X.idxOf i] else 0
  have small (i) (t : A i) := List.idxOf_lt_length_of_mem ((x i).mpr t)
  have e (i) (t : A i) : f i = Y[X.idxOf i]'(Nat.lt_of_lt_of_le (small i t) le) :=
    dite_eq_left _
  refine ⟨f,fun i t => ?_,fun i j u v eq => ?_⟩
  · rw [e i t]
    exact (y _).mp (List.getElem_mem _)
  · rw [e i u,e j v] at eq
    have z := nd.eq_of_getElem_eq _ _ eq
    exact (List.getElem_idxOf (small i u)).symm.trans
      ((show X[X.idxOf i]'(small i u) = X[X.idxOf j]'(small j v) by simp only [z]).trans
        (List.getElem_idxOf (small j v)))

def tagged (X : List Nat) (T : List G) : List (Nat × G) :=
  X.flatMap fun i => T.map fun t => (i,t)

theorem taggedLength (X : List Nat) (T : List G) :
    (tagged X T).length = X.length * T.length := by
  induction X with
  | nil => simp [tagged]
  | cons i X ih => simp [tagged] at ih ⊢; rw [ih,Nat.succ_mul,Nat.add_comm]

theorem taggedMem {X : List Nat} {T : List G} {p : Nat × G} :
    p ∈ tagged X T ↔ p.1 ∈ X ∧ p.2 ∈ T := by
  rcases p with ⟨i,t⟩
  simp [tagged]

theorem taggedNodup {X : List Nat} {T : List G} (hx : X.Nodup) (ht : T.Nodup) :
    (tagged X T).Nodup := by
  induction X with
  | nil => simp [tagged]
  | cons i X ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp hx
    refine List.nodup_append.mpr ⟨List.Pairwise.map (fun t => (i,t))
      (fun _ _ ne eq => ne (congrArg Prod.snd eq)) ht,ih nd,?_⟩
    intro a ha b hb eq
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
    rw [← eq] at hb
    exact fresh (taggedMem.mp hb).1

def Labels (A B : Nat → Prop) (p : Nat × G → Nat × G) : Prop :=
  (∀ z, A z.1 → B (p z).1) ∧ ∀ z w, A z.1 → A w.1 → p z = p w → z = w

theorem measure {A B : Nat → Prop} {p : Nat × G → Nat × G}
    {X Y : List Nat} {T : List G} (hx : X.Nodup) (ht : T.Nodup)
    (x : ∀ i, i ∈ X ↔ A i) (y : ∀ i, i ∈ Y ↔ B i) (t : ∀ g, g ∈ T)
    (h : Labels A B p) :
    X.length * T.length ≤ Y.length * T.length ∧
    ∀ u, B u.1 → (∀ z, A z.1 → p z ≠ u) → X.length * T.length < Y.length * T.length := by
  have a (z) (mem : z ∈ tagged X T) := (x _).mp (taggedMem.mp mem).1
  have unique : ((tagged X T).map p).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem
      (fun {_ _} u v ne eq => ne (h.2 _ _ (a _ u) (a _ v) eq)) (taggedNodup hx ht)
  have within : (tagged X T).map p ⊆ tagged Y T := by
    intro u mem
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mem
    exact taggedMem.mpr ⟨(y _).mpr (h.1 _ (a _ mz)),t _⟩
  constructor
  · simpa only [List.length_map,taggedLength] using unique.length_le_of_subset within
  intro u hu fresh
  have more : (u :: (tagged X T).map p).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,unique⟩
    intro mem
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp mem
    exact fresh _ (a _ hz) eq
  have within' : u :: (tagged X T).map p ⊆ tagged Y T := by
    intro v mem
    rcases List.mem_cons.mp mem with rfl|hv
    · exact taggedMem.mpr ⟨(y _).mpr hu,t _⟩
    · exact within hv
  simpa only [List.length_cons,List.length_map,taggedLength,Nat.lt_iff_add_one_le] using
    more.length_le_of_subset within'

theorem cancel [Grp G] [Numbered G] {A B : Nat → Prop} {p : Nat × G → Nat × G}
    (ba : ∃ n, ∀ i, A i → i ≤ n) (bb : ∃ n, ∀ i, B i → i ≤ n)
    (h : Labels A B p) :
    FitsIn A B ∧ ∀ u, B u.1 → (∀ z, A z.1 → p z ≠ u) →
      ∀ w, FitsIn (fun i => A i ∨ i = w) B := by
  obtain ⟨X,hx,x⟩ := enumerate ba
  obtain ⟨Y,hy,y⟩ := enumerate bb
  let d := fun t : Fin (Numbered.size G) => (Numbered.bij (G := G) |>.2 t).choose
  have de (t) : Numbered.index (d t) = t := (Numbered.bij (G := G) |>.2 t).choose_spec
  let T := (List.finRange (Numbered.size G)).map d
  have ht : T.Nodup := List.Pairwise.map d
    (fun _ _ ne eq => ne ((de _).symm.trans ((congrArg Numbered.index eq).trans (de _))))
    (List.nodup_finRange _)
  have t (g : G) : g ∈ T := List.mem_map.mpr
    ⟨Numbered.index g,List.mem_finRange _,Numbered.bij.1 (de _)⟩
  have pos : 0 < T.length := List.length_pos_of_mem (t Grp.one)
  obtain ⟨le,lt⟩ := measure hx ht x y t h
  constructor
  · apply realize x y hy
    exact Nat.le_of_not_gt fun no => Nat.not_lt_of_ge le (Nat.mul_lt_mul_of_pos_right no pos)
  intro u hu fresh w
  have lt' : X.length < Y.length := Nat.lt_of_not_ge fun no =>
    Nat.not_lt_of_ge (Nat.mul_le_mul_right _ no) (lt u hu fresh)
  exact realize (X := w :: X)
    (fun i => by simp only [List.mem_cons,x]; exact or_comm) y hy lt'

theorem boundTags [Numbered G] (f : G → Nat) : ∃ n, ∀ g, f g ≤ n := by
  let r := fun i => if t : ∃ g : G, tag g = i then f t.choose else 0
  obtain ⟨b,hb⟩ := Grid.finiteBound r (Numbered.size G)
  refine ⟨b,fun g => ?_⟩
  have h : ∃ v, tag v = tag g := ⟨g,rfl⟩
  have z := hb (tag g) (Nat.le_of_lt (tagLt g))
  unfold r at z
  rw [dite_eq_left h,tagInj h.choose_spec] at z
  exact z

theorem boundBox [Numbered G] (f : Nat → Nat → G → Nat) (n m : Nat) :
    ∃ d, ∀ i j g, i ≤ n → j ≤ m → f i j g ≤ d := by
  let one := fun i j => (boundTags (f i j)).choose
  let two := fun i => (Grid.finiteBound (one i) m).choose
  obtain ⟨d,hd⟩ := Grid.finiteBound two n
  exact ⟨d,fun i j g hi hj => Nat.le_trans ((boundTags (f i j)).choose_spec g)
    (Nat.le_trans ((Grid.finiteBound (one i) m).choose_spec j hj) (hd i hi))⟩

end Count
end Lift
