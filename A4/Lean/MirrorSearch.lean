import MirrorSamples

namespace Bi.Samples
open Layers Lift Lift.S
open scoped Classical

variable {X Y : Type}

/-- Enumerate all choices from the given finite lists. Entries off
the target set are irrelevant and have a fixed default value. -/
def choices [DecidableEq X] (d : Y × Y) (s : X → List (Y × Y)) :
    List X → List (X → Y × Y) :=
  List.foldr (fun x rest => (s x).flatMap fun p =>
    rest.map fun f i => if i = x then p else f i) [fun _ => d]

theorem choices_cons [DecidableEq X] (d : Y × Y) (s : X → List (Y × Y)) (x : X) (t : List X) :
    choices d s (x::t) = (s x).flatMap fun p =>
      (choices d s t).map fun f i => if i = x then p else f i := rfl

variable [DecidableEq X]

private theorem listed (d : Y × Y) (s : X → List (Y × Y)) (U : List X)
    {f : X → Y × Y} (h : ∀ x ∈ U, f x ∈ s x) :
    ∃ g ∈ choices d s U, ∀ x ∈ U, f x = g x := by
  induction U with
  | nil => exact ⟨_,List.mem_cons_self,fun _ e => (List.not_mem_nil e).elim⟩
  | cons x t ih =>
    obtain ⟨g,u,e⟩ := ih (fun a p => h a (List.mem_cons_of_mem _ p))
    refine ⟨fun i => if i = x then f x else g i,?_,?_⟩
    · rw [choices_cons]
      exact List.mem_flatMap.mpr ⟨f x,h x List.mem_cons_self,List.mem_map.mpr ⟨g,u,rfl⟩⟩
    intro i p
    by_cases eq : i = x
    · subst i
      exact (ite_eq_left rfl).symm
    exact (e i ((List.mem_cons.mp p).resolve_left eq)).trans (ite_eq_right eq).symm

private theorem proper (d : Y × Y) (s : X → List (Y × Y)) (U : List X)
    {f : X → Y × Y} (h : f ∈ choices d s U) : ∀ x ∈ U, f x ∈ s x := by
  induction U generalizing f with
  | nil => exact fun _ e => (List.not_mem_nil e).elim
  | cons x t ih =>
    rw [choices_cons] at h
    obtain ⟨p,u,v⟩ := List.mem_flatMap.mp h
    obtain ⟨g,w,rfl⟩ := List.mem_map.mp v
    intro i z
    by_cases eq : i = x
    · subst i
      simpa only [ite_true] using u
    simpa only [ite_eq_right eq] using ih w i ((List.mem_cons.mp z).resolve_left eq)

theorem searchIff {U : List X} {s : X → List (Y × Y)} (d : Y × Y) :
    Test U s ↔ ∃ f ∈ choices d s U, Distinct U f := by
  constructor
  · rintro ⟨f,df,h⟩
    obtain ⟨g,u,e⟩ := listed d s U h
    refine ⟨g,u,?_,?_⟩
    · intro a ha b hb eq
      rw [← e _ ha,← e _ hb] at eq
      exact df.1 a ha b hb eq
    · intro a ha b hb eq
      rw [← e _ ha,← e _ hb] at eq
      exact df.2 a ha b hb eq
  rintro ⟨f,u,df⟩
  exact ⟨f,df,proper d s U u⟩

abbrev Goal (G : Type) := Nat × Nat × G

variable {G : Type} {P : Nat → Nat → Prop} {q : Nat → Nat → G} {A : Act G} {I J : Nat → Prop}

def Targets (I J : Nat → Prop) (U : List (Goal G)) :=
  U.Nodup ∧ ∀ i m g, (i,m,g) ∈ U ↔ I i ∧ J m

theorem targets [Numbered G] (bi : Bdd I) (bj : Bdd J) :
    ∃ U : List (Goal G), Targets I J U := by
  obtain ⟨u,du,hu⟩ := Count.enumerate bi
  obtain ⟨v,dv,hv⟩ := Count.enumerate bj
  let d := fun t : Fin (Numbered.size G) => (Numbered.bij (G := G) |>.2 t).choose
  have de (t) : Numbered.index (d t) = t := (Numbered.bij (G := G) |>.2 t).choose_spec
  let T := (List.finRange (Numbered.size G)).map d
  have ht : T.Nodup := List.Pairwise.map d
    (fun _ _ ne eq => ne ((de _).symm.trans ((congrArg Numbered.index eq).trans (de _))))
    (List.nodup_finRange _)
  have t (g : G) : g ∈ T := List.mem_map.mpr
    ⟨Numbered.index g,List.mem_finRange _,Numbered.bij.1 (de _)⟩
  refine ⟨Count.tagged u (Count.tagged v T),Count.taggedNodup du (Count.taggedNodup dv ht),?_⟩
  intro i m g
  simp only [Count.taggedMem,hu,hv,t,and_true]

variable [Grp G]

def edges (P : Nat → Nat → Prop) (q : Nat → Nat → G) (A : Act G)
    (p : Goal G) (x y : S G) : Prop :=
  prod P q A x y = mid p.1 p.2.2 p.2.1

theorem rawPairs {U : List (Goal G)} (t : Targets I J U) :
    RawBox P q A I J ↔ Pairs U (edges P q A) := by
  constructor
  · rintro ⟨l,r,li,ri,e⟩
    let f := fun p : Goal G => (l p.1 p.2.2 p.2.1,r p.1 p.2.2 p.2.1)
    refine ⟨f,⟨?_,?_⟩,?_⟩
    · rintro ⟨i,m,g⟩ u ⟨j,n,k⟩ v z
      obtain ⟨rfl,rfl,rfl⟩ := li ((t.2 i m g).mp u) ((t.2 j n k).mp v) z
      rfl
    · rintro ⟨i,m,g⟩ u ⟨j,n,k⟩ v z
      obtain ⟨rfl,rfl,rfl⟩ := ri ((t.2 i m g).mp u) ((t.2 j n k).mp v) z
      rfl
    · rintro ⟨i,m,g⟩ u
      obtain ⟨a,b⟩ := (t.2 i m g).mp u
      exact e _ _ _ a b
  rintro ⟨f,d,e⟩
  refine ⟨fun i g m => (f (i,m,g)).1,fun i g m => (f (i,m,g)).2,?_,?_,?_⟩
  · intro i g m j y k a b z
    have eq := d.1 _ ((t.2 i m g).mpr a) _ ((t.2 j k y).mpr b) z
    cases eq
    exact ⟨rfl,rfl,rfl⟩
  · intro i g m j y k a b z
    have eq := d.2 _ ((t.2 i m g).mpr a) _ ((t.2 j k y).mpr b) z
    cases eq
    exact ⟨rfl,rfl,rfl⟩
  · intro i g m a b
    exact e _ ((t.2 i m g).mpr ⟨a,b⟩)

section
variable [Numbered G]

def numGoal (p : Goal G) := code (p.1,code (p.2.1,tag p.2.2))

omit [Grp G] in
theorem numInj : Function.Injective (numGoal (G := G)) := by
  rintro ⟨i,m,g⟩ ⟨j,n,k⟩ e
  simpa only [numGoal,codeInjective.eq_iff,Prod.mk.injEq,tagInj.eq_iff] using e

def goalEq : DecidableEq (Goal G) := fun x y =>
  if e : numGoal x = numGoal y then isTrue (numInj e)
  else isFalse (fun h => e (congrArg numGoal h))

def distinctCheck (U : List (Goal G)) (f : Goal G → S G × S G) : Bool :=
  U.all fun x => U.all fun y => numGoal x == numGoal y ||
    (encode tag (f x).1 != encode tag (f y).1 && encode tag (f x).2 != encode tag (f y).2)

omit [Grp G] in
theorem distinctIff {U : List (Goal G)} {f : Goal G → S G × S G} :
    distinctCheck U f = true ↔ Distinct U f := by
  simp only [distinctCheck,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,bne_iff_ne,numInj.eq_iff,Ne,(encInj tagInj).eq_iff]
  constructor
  · intro h
    exact ⟨fun a ha b hb e => (h a ha b hb).resolve_right (fun t => t.1 e),
      fun a ha b hb e => (h a ha b hb).resolve_right (fun t => t.2 e)⟩
  intro h a ha b hb
  by_cases e : a = b
  · exact .inl e
  exact .inr ⟨fun u => e (h.1 a ha b hb u),fun u => e (h.2 a ha b hb u)⟩

/-- The finite check uses only the list of targets and the local lists.
Producing valid lists for arbitrary input predicates is a separate issue. -/
def check (U : List (Goal G)) (s : Goal G → List (S G × S G)) : Bool :=
  (@choices _ _ goalEq (base,base) s U).any (distinctCheck U)

omit [Grp G] in
theorem checkIff {U : List (Goal G)} {s : Goal G → List (S G × S G)} :
    check U s = true ↔ Test U s := by
  letI : DecidableEq (Goal G) := goalEq
  simp only [check,List.any_eq_true,distinctIff]
  exact (searchIff (base,base)).symm

theorem rawGiven {U : List (Goal G)} (t : Targets I J U)
    {s : Goal G → List (S G × S G)}
    (samples : ∀ x ∈ U, Sample (edges P q A x) (budget U.length) (s x)) :
    RawBox P q A I J ↔ check U s = true :=
  (rawPairs t).trans ((testIff t.1 samples).trans checkIff.symm)

/-- A choice of representatives depends only on a single target's
edge relation and the total number of targets. -/
noncomputable def menus (P : Nat → Nat → Prop) (q : Nat → Nat → G) (A : Act G)
    (n : Nat) (x : Goal G) :=
  localList (edges P q A x) (budget n)

theorem rawFinite (bi : Bdd I) (bj : Bdd J) :
    ∃ U : List (Goal G), Targets I J U ∧
      (∀ x ∈ U, Sample (edges P q A x) (budget U.length) (menus P q A U.length x)) ∧
      (RawBox P q A I J ↔ check U (menus P q A U.length) = true) := by
  obtain ⟨U,t⟩ := targets (G := G) bi bj
  have samples (x : Goal G) (_ : x ∈ U) :
      Sample (edges P q A x) (budget U.length) (menus P q A U.length x) := valid _ _
  exact ⟨U,t,samples,rawGiven t samples⟩

end
end Bi.Samples
