import VerticalBase

/-!
Reserve one rich row per missing suffix at each input. When a new input
first serves an arbitrary column, a single transposition frees the given
label without losing any of the reservations. Every later use of this
input will fill a missing suffix from its own reservation.
-/

namespace Grid
open Layers

namespace Vert
open Route

variable {P : Nat → Nat → Prop} {b : Nat → Nat → Nat} {r : Graph}

def Supply (P : Nat → Nat → Prop) (b : Nat → Nat → Nat) (f : Nat → Nat) : Prop :=
  (∀ m, Gap b m → Rich P (f m)) ∧ ∀ m n, Gap b m → Gap b n → f m = f n → m = n

def Reserved (P : Nat → Nat → Prop) (b : Nat → Nat → Nat) (r : Graph) (i : Nat) : Prop :=
  ∃ f, Supply P b f ∧ ∀ m t j, Gap b m → r i t j (f m) → t = m

structure Valid (P : Nat → Nat → Prop) (b : Nat → Nat → Nat) (r : Graph) : Prop where
  good : Good P r
  spare : ∀ i, Reserved P b r i
  rare : ∀ ⦃i m j l t k d⦄, r i m j l → r i t k d → ¬ Gap b m → ¬ Gap b t → m = t

theorem avoid (e : Extra P b) (l : Nat) : ∃ f, Supply P b f ∧ ∀ m, Gap b m → f m ≠ l := by
  obtain ⟨f,h,u⟩ := e
  by_cases hit : ∃ n, Gap b n ∧ f n = l
  · obtain ⟨n,hn,rfl⟩ := hit
    let s := swap n (b 0 0)
    have inj : Function.Injective s := (swapBij _ _).1
    have key (m) (hm : Gap b m) : Key b (s m) := by
      unfold s swap
      split
      · exact .inr rfl
      split
      · exact .inl hn
      · exact .inl hm
    have sn : s (b 0 0) = n := by
      unfold s swap
      split <;> simp_all
    refine ⟨fun m => f (s m),⟨fun m hm => h _ (key m hm),?_⟩,?_⟩
    · exact fun i j hi hj v => inj (u _ _ (key i hi) (key j hj) v)
    · intro m hm v
      have q := u _ n (key m hm) (.inl hn) v
      exact hm 0 0 (inj (sn.trans q.symm))
  · exact ⟨f,⟨fun m hm => h m (.inl hm),
      fun i j hi hj => u i j (.inl hi) (.inl hj)⟩,fun m hm v => hit ⟨m,hm,v⟩⟩

theorem emptyValid (e : Extra P b) : Valid P b (fun _ _ _ _ => False) := by
  constructor
  · constructor
    · exact ⟨0,fun _ _ _ _ h => h.elim⟩
    · exact fun _ _ _ _ h => h.elim
    · exact fun _ _ _ _ _ _ h => h.elim
    · exact fun _ _ _ _ _ _ h => h.elim
    · exact fun _ _ _ _ _ _ h => h.elim
  · obtain ⟨f,h,_⟩ := avoid e 0
    exact fun _ => ⟨f,h,fun _ _ _ _ z => z.elim⟩
  · exact fun _ _ _ _ _ _ _ h => h.elim

theorem addGap (h : Valid P b r) (i m : Nat) :
    ∃ s, Valid P b s ∧ Ext r s ∧ (Gap b m → ∃ j l, s i m j l) := by
  by_cases g : Gap b m
  case neg => exact ⟨r,h,fun _ _ _ _ t => t,fun t => (g t).elim⟩
  by_cases hit : ∃ j l, r i m j l
  · exact ⟨r,h,fun _ _ _ _ t => t,fun _ => hit⟩
  obtain ⟨n,bd⟩ := h.good.bounded
  obtain ⟨f,hf,u⟩ := h.spare i
  obtain ⟨j,hj,p⟩ := hf.1 m g n
  have free (t k) (v : r i t k (f m)) : False := by
    have eq := u m t k g v
    exact hit ⟨k,f m,eq ▸ v⟩
  have ok := insertGood h.good i m j (f m) p
    (fun k d t => hit ⟨k,d,t⟩) (fun _ _ t => Nat.not_lt_of_ge (bd t).2.2.1 hj) free
  refine ⟨insertEdge r i m j (f m),⟨ok,?_,?_⟩,fun _ _ _ _ v => .inl v,
    fun _ => ⟨j,f m,.inr ⟨rfl,rfl,rfl,rfl⟩⟩⟩
  · intro a
    by_cases eq : a = i
    · subst a
      refine ⟨f,hf,?_⟩
      rintro t w k ht (v|z)
      · exact u t w k ht v
      · exact z.2.1.trans (hf.2 t m ht g z.2.2.2).symm
    · obtain ⟨d,hd,du⟩ := h.spare a
      refine ⟨d,hd,?_⟩
      rintro t w k ht (v|z)
      · exact du t w k ht v
      · exact (eq z.1).elim
  · rintro a t k d w y z (v|v) (q|q) nt nw
    · exact h.rare v q nt nw
    · exact (nw (q.2.1.symm ▸ g)).elim
    · exact (nt (v.2.1.symm ▸ g)).elim
    · exact v.2.1.trans q.2.1.symm

theorem addColumn (cols : ∀ j, ∃ l, P l j) (e : Extra P b)
    (h : Valid P b r) (j m : Nat) :
    ∃ s, Valid P b s ∧ Ext r s ∧ ∃ i l, s i m j l := by
  by_cases hit : ∃ i l, r i m j l
  · exact ⟨r,h,fun _ _ _ _ t => t,hit⟩
  obtain ⟨n,bd⟩ := h.good.bounded
  obtain ⟨l,p⟩ := cols j
  obtain ⟨f,hf,u⟩ := avoid e l
  have fresh {a t k d} (v : r a t k d) : a ≠ n+1 := Nat.ne_of_lt (Nat.lt_succ_of_le (bd v).1)
  have ok := insertGood h.good (n+1) m j l p (fun _ _ t => fresh t rfl)
    (fun a d t => hit ⟨a,d,t⟩) (fun _ _ t => fresh t rfl)
  refine ⟨insertEdge r (n+1) m j l,⟨ok,?_,?_⟩,fun _ _ _ _ v => .inl v,
    n+1,l,.inr ⟨rfl,rfl,rfl,rfl⟩⟩
  · intro a
    by_cases eq : a = n+1
    · refine ⟨f,hf,?_⟩
      rintro t w k ht (v|z)
      · exact (fresh v eq).elim
      · exact (u t ht z.2.2.2).elim
    · obtain ⟨d,hd,du⟩ := h.spare a
      refine ⟨d,hd,?_⟩
      rintro t w k ht (v|z)
      · exact du t w k ht v
      · exact (eq z.1).elim
  · rintro a t k d w y z (v|v) (q|q) nt nw
    · exact h.rare v q nt nw
    · exact (fresh v q.1).elim
    · exact (fresh q v.1).elim
    · exact v.2.1.trans q.2.1.symm

def Done (b : Nat → Nat → Nat) (r : Graph) (a : Nat × Nat) : Prop :=
  (Gap b a.2 → ∃ j l, r a.1 a.2 j l) ∧ (∃ i l, r i a.2 a.1 l)

theorem extendPair (h : Support P) (e : Extra P b) (a : Nat × Nat) (g : {r // Valid P b r}) :
    ∃ t : {r // Valid P b r}, Ext g.val t.val ∧ Done b t.val a := by
  obtain ⟨s,hs,u,x⟩ := addGap g.property a.1 a.2
  obtain ⟨t,ht,v,y⟩ := addColumn h.cols e hs a.1 a.2
  refine ⟨⟨t,ht⟩,fun _ _ _ _ z => v (u z),?_,y⟩
  intro gap
  obtain ⟨j,l,w⟩ := x gap
  exact ⟨j,l,v w⟩

theorem stages (h : Support P) (e : Extra P b) :
    ∃ f : Nat → Graph, (∀ n, Valid P b (f n)) ∧
      (∀ m n, m ≤ n → Ext (f m) (f n)) ∧ (∀ a, Done b (f (code a + 1)) a) := by
  let f : Nat → {r // Valid P b r} :=
    Nat.rec ⟨_,emptyValid e⟩ (fun n g => (extendPair h e (decode n) g).choose)
  have st (n) : Ext (f n).val (f (n+1)).val ∧ Done b (f (n+1)).val (decode n) :=
    (extendPair h e (decode n) (f n)).choose_spec
  refine ⟨fun n => (f n).val,fun n => (f n).property,?_,?_⟩
  · intro m n u
    induction u with
    | refl => exact fun _ _ _ _ t => t
    | step _ ih => exact fun _ _ _ _ t => (st _).1 (ih t)
  · intro a
    have z := (st (code a)).2
    rw [decodeCode] at z
    exact z

end Vert

theorem verticalRoute {P : Nat → Nat → Prop} {b : Nat → Nat → Nat}
    (h : Support P) (e : Extra P b) : ∃ E, Vertical P b E := by
  obtain ⟨f,v,u,c⟩ := Vert.stages h e
  let E : Route.Graph := fun i m j l => ∃ n, f n i m j l
  have both {i m j l a t k d} (x : E i m j l) (y : E a t k d) :
      ∃ n, f n i m j l ∧ f n a t k d := by
    obtain ⟨p,hp⟩ := x
    obtain ⟨n,hn⟩ := y
    exact ⟨max p n,u _ _ (Nat.le_max_left _ _) hp,u _ _ (Nat.le_max_right _ _) hn⟩
  refine ⟨E,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro i m j l ⟨n,t⟩
    exact (v n).good.ok t
  · intro i m j l k d x y
    obtain ⟨n,s,t⟩ := both x y
    exact (v n).good.row s t
  · intro i m j l a d x y
    obtain ⟨n,s,t⟩ := both x y
    exact (v n).good.col s t
  · intro i m j l t k x y
    obtain ⟨n,s,w⟩ := both x y
    exact (v n).good.lab s w
  · intro i m j l t k d x y
    obtain ⟨n,s,w⟩ := both x y
    exact (v n).rare s w
  · intro i m hm
    obtain ⟨j,l,t⟩ := (c (i,m)).1 hm
    exact ⟨j,l,_,t⟩
  · intro j m
    obtain ⟨i,l,t⟩ := (c (j,m)).2
    exact ⟨i,l,_,t⟩

end Grid
