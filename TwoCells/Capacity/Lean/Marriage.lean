import Cancel

/- Finite left side, arbitrary right side. The proof uses rotations of
   a matching missing one vertex. No infinite Hall assertion is used. -/
namespace Bi
open Lift.Count

def Bdd (X : Nat → Prop) : Prop := ∃ n, ∀ i, X i → i ≤ n

def Neigh (R : Nat → Nat → Prop) (X : Nat → Prop) (j : Nat) : Prop :=
  ∃ i, X i ∧ R i j

theorem ontoFinite {X : Nat → Prop} {f : Nat → Nat} (fin : Bdd X)
    (into : ∀ i, X i → X (f i)) (inj : ∀ i j, X i → X j → f i = f j → i = j)
    (j : Nat) (hj : X j) : ∃ i, X i ∧ f i = j := by
  obtain ⟨L,nd,mem⟩ := enumerate fin
  have distinct : (L.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun {_ _} a b ne e =>
      ne (inj _ _ ((mem _).mp a) ((mem _).mp b) e)) nd
  apply Classical.byContradiction
  intro no
  have more : (j :: L.map f).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,distinct⟩
    intro h
    obtain ⟨i,m,e⟩ := List.mem_map.mp h
    exact no ⟨i,(mem i).mp m,e⟩
  have within : j :: L.map f ⊆ L := by
    intro k m
    rcases List.mem_cons.mp m with rfl|z
    · exact (mem _).mpr hj
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp z
    exact (mem _).mpr (into i ((mem _).mp u))
  have bad := more.length_le_of_subset within
  simp only [List.length_cons,List.length_map] at bad
  exact Nat.not_succ_le_self _ bad

open Grid in
theorem permCore {X K : Nat → Prop} {f : Nat → Nat} (fin : Bdd K)
    (sub : ∀ i, X i → K i) (into : ∀ i, X i → K (f i))
    (inj : ∀ i j, X i → X j → f i = f j → i = j) :
    ∃ π : Nat → Nat, Function.Bijective π ∧ (∀ i, X i → π i = f i) ∧ ∀ i, ¬ K i → π i = i := by
  have stage (n : Nat) : ∃ π : Nat → Nat, Function.Bijective π ∧
      (∀ i, i < n → X i → π i = f i) ∧ ∀ i, ¬ K i → π i = i := by
    induction n with
    | zero =>
      exact ⟨id,⟨fun {_ _} h => h,fun i => ⟨i,rfl⟩⟩,
        fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨π,hπ,e,fix⟩ := ih
      by_cases t : X n
      · refine ⟨fun i => swap (π n) (f n) (π i),⟨?_,?_⟩,?_,?_⟩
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
        · intro i hi
          have u : π i ≠ π n := fun h => hi ((hπ.1 h).symm ▸ sub n t)
          have v : π i ≠ f n := fun h => hi (((fix i hi).symm.trans h).symm ▸ into n t)
          simp only [swap,ite_eq_right u,ite_eq_right v]
          exact fix i hi
      · refine ⟨π,hπ,fun i hi ti => e i ?_ ti,fix⟩
        have : i ≠ n := fun q => t (q ▸ ti)
        omega
  obtain ⟨n,b⟩ := fin
  obtain ⟨π,hπ,e,fix⟩ := stage (n+1)
  exact ⟨π,hπ,fun i t => e i (Nat.lt_succ_of_le (b i (sub i t))) t,fix⟩

namespace Hall

def Match (R : Nat → Nat → Prop) (X : Nat → Prop) (g : Nat → Nat) : Prop :=
  (∀ i, X i → R i (g i)) ∧ ∀ i j, X i → X j → g i = g j → i = j

def Drop (X : Nat → Prop) (y : Nat) (i : Nat) : Prop := X i ∧ i ≠ y

variable {R : Nat → Nat → Prop} {X : Nat → Prop} {f g : Nat → Nat} {o y j : Nat}

theorem insertEdge (h : Match R (Drop X y) g) (edge : R y j)
    {Z : Nat → Prop} (sub : ∀ i, Z i → X i) (free : ∀ i, Z i → i ≠ y → g i ≠ j) :
    Match R Z (fun i => if i = y then j else g i) := by
  constructor
  · intro i u
    change R i (if i = y then j else g i)
    split
    · rename_i eq
      exact eq.symm ▸ edge
    · rename_i ne
      exact h.1 i ⟨sub i u,ne⟩
  intro a b u v e
  change (if a = y then j else g a) = (if b = y then j else g b) at e
  split at e <;> split at e
  · rename_i a' b'
    exact a'.trans b'.symm
  · rename_i _ d
    exact (free b v d e.symm).elim
  · rename_i d _
    exact (free a u d e).elim
  · rename_i d k
    exact h.2 a b ⟨sub a u,d⟩ ⟨sub b v,k⟩ e

/- Each member of B can be exposed without touching f outside B or
   taking any right vertex beyond the original image of f. -/
def Active (R : Nat → Nat → Prop) (X : Nat → Prop) (f : Nat → Nat)
    (o : Nat) (B : Nat → Prop) : Prop :=
  ∀ y, B y → X y ∧ ∃ g, Match R (Drop X y) g ∧
    (∀ i, ¬ B i → g i = f i) ∧
    ∀ i, Drop X y i → ∃ t, Drop X o t ∧ f t = g i

theorem grow (fin : Bdd X) (root : X o) (start : Match R (Drop X o) f)
    (h : ∀ Y : Nat → Prop, (∀ i, Y i → X i) → FitsIn Y (Neigh R Y)) :
    ∃ k, Match R X k := by
  apply Classical.byContradiction
  intro stuck
  let Y := fun i => ∃ B, Active R X f o B ∧ B i
  have init : Y o := by
    refine ⟨fun i => i = o,?_,rfl⟩
    rintro _ rfl
    exact ⟨root,f,start,fun _ _ => rfl,fun i p => ⟨i,p,rfl⟩⟩
  have sub : ∀ i, Y i → X i := by
    rintro i ⟨_,a,b⟩
    exact (a i b).1
  have covered (z : Nat) (hz : Neigh R Y z) : ∃ t, Drop Y o t ∧ f t = z := by
    obtain ⟨y,⟨B,active,by'⟩,edge⟩ := hz
    obtain ⟨_,g,m,agree,used⟩ := active y by'
    have occupied : ∃ i, Drop X y i ∧ g i = z := by
      apply Classical.byContradiction
      intro free
      exact stuck ⟨_,insertEdge m edge (fun _ u => u)
        (fun i p ne e => free ⟨i,⟨p,ne⟩,e⟩)⟩
    obtain ⟨i,u,eq⟩ := occupied
    obtain ⟨t,v,te⟩ := used i u
    have tz := te.trans eq
    refine ⟨t,⟨?_,v.2⟩,tz⟩
    by_cases b : B t
    · exact ⟨B,active,b⟩
    have ty : t ≠ y := fun e => b (e.symm ▸ by')
    have gt := (agree t b).trans tz
    refine ⟨fun a => B a ∨ a = t,?_,.inr rfl⟩
    rintro a (ba|e)
    · obtain ⟨xa,k,ok,fix,range⟩ := active a ba
      exact ⟨xa,k,ok,fun l n => fix l fun e => n (.inl e),range⟩
    · subst a
      have free (a) (p : Drop X t a) (d : a ≠ y) (e : g a = z) : False :=
        p.2 (m.2 a t ⟨p.1,d⟩ ⟨v.1,ty⟩ (e.trans gt.symm))
      refine ⟨v.1,_,insertEdge m edge (fun _ p => p.1) free,?_,?_⟩
      · intro l n
        have ne : l ≠ y := fun e => n (.inl (e.symm ▸ by'))
        exact (ite_eq_right ne).trans (agree l fun p => n (.inl p))
      · intro l p
        split
        · exact ⟨t,v,tz⟩
        · rename_i d
          exact used l ⟨p.1,d⟩
  obtain ⟨g,into,inj⟩ := h Y sub
  classical
  let p := fun i => if k : Y i then (covered _ (into i k)).choose else o
  have hp (i) (k : Y i) : Drop Y o (p i) ∧ f (p i) = g i := by
    unfold p
    rw [dite_eq_left k]
    exact (covered _ (into i k)).choose_spec
  have one (a b) (u : Y a) (v : Y b) (e : p a = p b) : a = b :=
    inj a b u v ((hp a u).2.symm.trans ((congrArg f e).trans (hp b v).2))
  obtain ⟨n,bound⟩ := fin
  have small : Bdd Y := ⟨n,fun i u => bound i (sub i u)⟩
  obtain ⟨i,k,e⟩ := ontoFinite small (fun i u => (hp i u).1.1) one o init
  exact (hp i k).1.2 e

end Hall

theorem marriage {R : Nat → Nat → Prop} {X : Nat → Prop} (fin : Bdd X)
    (h : ∀ Y : Nat → Prop, (∀ i, Y i → X i) → FitsIn Y (Neigh R Y)) :
    ∃ f : Nat → Nat, (∀ i, X i → R i (f i)) ∧ ∀ i j, X i → X j → f i = f j → i = j := by
  let Z := fun n i => X i ∧ i < n
  have stage (n : Nat) : ∃ f, Hall.Match R (Z n) f := by
    induction n with
    | zero =>
      exact ⟨id,fun _ a => (Nat.not_lt_zero _ a.2).elim,fun _ _ _ _ e => e⟩
    | succ n ih =>
      obtain ⟨f,m⟩ := ih
      have restrict (W : Nat → Prop) (s : ∀ i, W i → Z n i) : Hall.Match R W f :=
        ⟨fun i a => m.1 i (s i a),fun i j a b => m.2 i j (s i a) (s j b)⟩
      by_cases t : X n
      · have start := restrict (Hall.Drop (Z (n+1)) n) (fun _ a =>
          ⟨a.1.1,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.1.2) a.2⟩)
        exact Hall.grow ⟨n,fun _ a => Nat.le_of_lt_succ a.2⟩ ⟨t,Nat.lt_succ_self _⟩
          start (fun Y k => h Y fun i a => (k i a).1)
      · exact ⟨f,restrict _ (fun i a =>
          ⟨a.1,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.2) (fun e => t (e ▸ a.1))⟩)⟩
  obtain ⟨n,b⟩ := fin
  obtain ⟨f,m⟩ := stage (n+1)
  have w (i) (a : X i) : Z (n+1) i := ⟨a,Nat.lt_succ_of_le (b i a)⟩
  exact ⟨f,fun i a => m.1 i (w i a),fun i j a c => m.2 i j (w i a) (w j c)⟩

end Bi
