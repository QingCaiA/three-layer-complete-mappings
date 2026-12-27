import Common

/-!
Countably many coupled permutation tables. A record (i, μ, j, l) assigns
input i to output j in table μ and spends label l at input i.  Labels at
the same input cannot be reused even across different tables.
-/

namespace Route

open Layers

abbrev Graph := Nat → Nat → Nat → Nat → Prop

variable {P : Nat → Nat → Prop} {r s : Graph}

structure Good (P : Nat → Nat → Prop) (r : Graph) : Prop where
  bounded : ∃ n, ∀ ⦃i μ j l⦄, r i μ j l → i ≤ n ∧ μ ≤ n ∧ j ≤ n ∧ l ≤ n
  ok : ∀ ⦃i μ j l⦄, r i μ j l → P l j
  row : ∀ ⦃i μ j l k d⦄, r i μ j l → r i μ k d → j = k ∧ l = d
  col : ∀ ⦃i μ j l a d⦄, r i μ j l → r a μ j d → i = a
  lab : ∀ ⦃i μ j l t k⦄, r i μ j l → r i t k l → μ = t

def Ext (r s : Graph) : Prop := ∀ ⦃i μ j l⦄, r i μ j l → s i μ j l

def insertEdge (r : Graph) (i μ j l : Nat) : Graph :=
  fun a t k d => r a t k d ∨ a = i ∧ t = μ ∧ k = j ∧ d = l

theorem insertGood (h : Good P r) (i μ j l : Nat) (ok : P l j)
    (row : ∀ k d, ¬ r i μ k d) (col : ∀ a d, ¬ r a μ j d)
    (lab : ∀ t k, ¬ r i t k l) : Good P (insertEdge r i μ j l) := by
  obtain ⟨n,b⟩ := h.bounded
  constructor
  · refine ⟨n+i+μ+j+l,?_⟩
    rintro a t k d (ha|⟨rfl,rfl,rfl,rfl⟩)
    · have := b ha
      omega
    · omega
  · rintro a t k d (ha|⟨rfl,rfl,rfl,rfl⟩)
    · exact h.ok ha
    · exact ok
  · rintro a t k d u v (ha|⟨rfl,rfl,rfl,rfl⟩) (hb|he)
    · exact h.row ha hb
    · rcases he with ⟨rfl,rfl,rfl,rfl⟩
      exact False.elim (row _ _ ha)
    · exact False.elim (row _ _ hb)
    · exact ⟨he.2.2.1.symm,he.2.2.2.symm⟩
  · rintro a t k d u v (ha|⟨rfl,rfl,rfl,rfl⟩) (hb|he)
    · exact h.col ha hb
    · rcases he with ⟨rfl,rfl,rfl,rfl⟩
      exact False.elim (col _ _ ha)
    · exact False.elim (col _ _ hb)
    · exact he.1.symm
  · rintro a t k d u v (ha|⟨rfl,rfl,rfl,rfl⟩) (hb|he)
    · exact h.lab ha hb
    · rcases he with ⟨rfl,rfl,rfl,rfl⟩
      exact False.elim (lab _ _ ha)
    · exact False.elim (lab _ _ hb)
    · exact he.2.1.symm

theorem fillRow (wide : ∀ n : Nat, ∃ l j, n < l ∧ n < j ∧ P l j)
    (h : Good P r) (i μ : Nat) :
    ∃ s, Good P s ∧ Ext r s ∧ ∃ j l, s i μ j l := by
  by_cases e : ∃ j l, r i μ j l
  · exact ⟨r,h,fun _ _ _ _ a => a,e⟩
  obtain ⟨n,b⟩ := h.bounded
  obtain ⟨l,j,hl,hj,p⟩ := wide n
  have g := insertGood h i μ j l p
    (fun k d t => e ⟨k,d,t⟩)
    (fun _ _ t => Nat.not_lt_of_ge (b t).2.2.1 hj)
    (fun _ _ t => Nat.not_lt_of_ge (b t).2.2.2 hl)
  exact ⟨_,g,fun _ _ _ _ a => .inl a, j,l,.inr ⟨rfl,rfl,rfl,rfl⟩⟩

theorem fillCol (cols : ∀ j, ∃ l, P l j) (h : Good P r) (j μ : Nat) :
    ∃ s, Good P s ∧ Ext r s ∧ ∃ i l, s i μ j l := by
  by_cases e : ∃ i l, r i μ j l
  · exact ⟨r,h,fun _ _ _ _ a => a,e⟩
  obtain ⟨n,b⟩ := h.bounded
  obtain ⟨l,p⟩ := cols j
  have g := insertGood h (n+1) μ j l p
    (fun _ _ t => Nat.not_succ_le_self _ (b t).1)
    (fun a d t => e ⟨a,d,t⟩)
    (fun _ _ t => Nat.not_succ_le_self _ (b t).1)
  exact ⟨_,g,fun _ _ _ _ a => .inl a,n+1,l,.inr ⟨rfl,rfl,rfl,rfl⟩⟩

noncomputable def decode (n : Nat) : Nat × Nat := by
  classical
  exact if h : ∃ a, code a = n then h.choose else (0,0)

theorem decodeCode (a : Nat × Nat) : decode (code a) = a := by
  have h : ∃ b, code b = code a := ⟨a,rfl⟩
  unfold decode
  rw [dite_eq_left h]
  exact codeInjective h.choose_spec

def Covers (r : Graph) (a : Nat × Nat) : Prop :=
  (∃ j l, r a.1 a.2 j l) ∧ (∃ i l, r i a.2 a.1 l)

theorem extendBoth (cols : ∀ j, ∃ l, P l j)
    (wide : ∀ n : Nat, ∃ l j, n < l ∧ n < j ∧ P l j)
    (a : Nat × Nat) (g : {r // Good P r}) :
    ∃ t : {r // Good P r}, Ext g.val t.val ∧ Covers t.val a := by
  obtain ⟨s,hs,e,⟨j,l,k⟩⟩ := fillRow wide g.property a.1 a.2
  obtain ⟨t,ht,f,z⟩ := fillCol cols hs a.1 a.2
  exact ⟨⟨t,ht⟩,fun _ _ _ _ v => f (e v),⟨j,l,f k⟩,z⟩

theorem history (cols : ∀ j, ∃ l, P l j)
    (wide : ∀ n : Nat, ∃ l j, n < l ∧ n < j ∧ P l j) :
    ∃ f : Nat → Graph, (∀ n, Good P (f n)) ∧
      (∀ m n, m ≤ n → Ext (f m) (f n)) ∧ (∀ a, Covers (f (code a + 1)) a) := by
  have emp : Good P (fun _ _ _ _ => False) := by
    constructor
    · exact ⟨0,fun _ _ _ _ h => h.elim⟩
    · exact fun _ _ _ _ h => h.elim
    · exact fun _ _ _ _ _ _ h => h.elim
    · exact fun _ _ _ _ _ _ h => h.elim
    · exact fun _ _ _ _ _ _ h => h.elim
  let f : Nat → {r // Good P r} :=
    Nat.rec ⟨_,emp⟩ (fun n g => (extendBoth cols wide (decode n) g).choose)
  have st (n) : Ext (f n).val (f (n+1)).val ∧ Covers (f (n+1)).val (decode n) :=
    (extendBoth cols wide (decode n) (f n)).choose_spec
  refine ⟨fun n => (f n).val,fun n => (f n).property,?_,?_⟩
  · intro m n e
    induction e with
    | refl => exact fun _ _ _ _ h => h
    | step e ih => exact fun _ _ _ _ h => (st _).1 (ih h)
  · intro a
    have h := (st (code a)).2
    rw [decodeCode] at h
    exact h

theorem infiniteRoute (cols : ∀ j, ∃ l, P l j)
    (wide : ∀ n : Nat, ∃ l j, n < l ∧ n < j ∧ P l j) :
    ∃ π w : Nat → Nat → Nat, (∀ μ, Function.Bijective (π μ)) ∧
      (∀ i, Function.Injective (w i)) ∧ (∀ i μ, P (w i μ) (π μ i)) := by
  obtain ⟨f,h,e,c⟩ := history cols wide
  let R : Graph := fun i μ j l => ∃ n, f n i μ j l
  have both {i μ j l a t k d} (u : R i μ j l) (v : R a t k d) :
      ∃ n, f n i μ j l ∧ f n a t k d := by
    obtain ⟨m,hm⟩ := u
    obtain ⟨n,hn⟩ := v
    exact ⟨max m n, e _ _ (Nat.le_max_left _ _) hm, e _ _ (Nat.le_max_right _ _) hn⟩
  have row (i μ : Nat) : ∃ p : Nat × Nat, R i μ p.1 p.2 := by
    obtain ⟨j,l,k⟩ := (c (i,μ)).1
    exact ⟨(j,l),_,k⟩
  let π := fun μ i => (row i μ).choose.1
  let w := fun i μ => (row i μ).choose.2
  have hit (i μ) : R i μ (π μ i) (w i μ) := (row i μ).choose_spec
  refine ⟨π,w,fun μ => ⟨?_,?_⟩,?_,?_⟩
  · intro i a eq
    have k := hit i μ
    rw [eq] at k
    obtain ⟨n,u,v⟩ := both k (hit a μ)
    exact (h n).col u v
  · intro j
    obtain ⟨i,l,k⟩ := (c (j,μ)).2
    have z : R i μ j l := ⟨_,k⟩
    obtain ⟨n,u,v⟩ := both (hit i μ) z
    exact ⟨i,((h n).row u v).1⟩
  · intro i μ t eq
    have k := hit i μ
    rw [eq] at k
    obtain ⟨n,u,v⟩ := both k (hit i t)
    exact (h n).lab u v
  · intro i μ
    obtain ⟨n,k⟩ := hit i μ
    exact (h n).ok k

end Route
