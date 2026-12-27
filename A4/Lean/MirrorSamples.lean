import FloorBox
import FloorSparse

namespace Bi.Samples
open Layers Lift Lift.S
open scoped Classical

variable {X Y : Type}

/-- A local set of candidates for a single target. All tests below
concern this target alone, without assuming a simultaneous assignment. -/
def Sample (E : Y → Y → Prop) (n : Nat) (s : List (Y × Y)) : Prop :=
  s.length ≤ (n+1)*(n+1) ∧ (∀ p ∈ s, E p.1 p.2) ∧
    ∀ l r : List Y, l.length + r.length ≤ n →
      ∀ a b, E a b → a ∉ l → b ∉ r →
        ∃ p ∈ s, p.1 ∉ l ∧ p.2 ∉ r

private theorem oneSide (D : Y → Prop) (n : Nat) :
    ∃ s : List Y, s.length ≤ n+1 ∧ (∀ x ∈ s, D x) ∧
      ∀ l : List Y, l.length ≤ n → ∀ a, D a → a ∉ l → ∃ b ∈ s, b ∉ l := by
  induction n generalizing D with
  | zero =>
    by_cases ex : ∃ x, D x
    · obtain ⟨x,h⟩ := ex
      refine ⟨[x],Nat.le_refl _,?_,?_⟩
      · intro y e
        have z : y = x := List.mem_singleton.mp e
        exact z.symm ▸ h
      intro l small _ _ _
      exact ⟨x,List.mem_cons_self,fun e => Nat.not_lt_of_ge small (List.length_pos_of_mem e)⟩
    exact ⟨[],Nat.zero_le _,fun _ e => (List.not_mem_nil e).elim,fun _ _ a h => (ex ⟨a,h⟩).elim⟩
  | succ n ih =>
    by_cases ex : ∃ x, D x
    · obtain ⟨x,h⟩ := ex
      obtain ⟨s,sz,ok,rep⟩ := ih (fun y => D y ∧ y ≠ x)
      refine ⟨x::s,Nat.succ_le_succ sz,?_,?_⟩
      · intro y e
        rcases List.mem_cons.mp e with rfl|u
        · exact h
        · exact (ok y u).1
      intro l small a ha good
      by_cases q : x ∈ l
      · have ne : a ≠ x := fun e => good (e.symm ▸ q)
        have short : (l.erase x).length ≤ n := by rw [List.length_erase_of_mem q]; omega
        obtain ⟨b,m,t⟩ := rep (l.erase x) short a ⟨ha,ne⟩
          (fun e => good ((List.mem_erase_of_ne ne).mp e))
        exact ⟨b,List.mem_cons_of_mem _ m,fun e =>
          t ((List.mem_erase_of_ne (ok b m).2).mpr e)⟩
      exact ⟨x,List.mem_cons_self,q⟩
    exact ⟨[],Nat.zero_le _,fun _ e => (List.not_mem_nil e).elim,fun _ _ a h => (ex ⟨a,h⟩).elim⟩

/-- Choose a pivot edge. If it is blocked, one forbidden endpoint
is accounted for. Keep its two truncated stars and recurse only on
edges disjoint from both endpoints. The size bound is quadratic. -/
theorem sampleExists (E : Y → Y → Prop) (n : Nat) : ∃ s, Sample E n s := by
  induction n generalizing E with
  | zero =>
    by_cases ex : ∃ x y, E x y
    · obtain ⟨x,y,h⟩ := ex
      refine ⟨[(x,y)],Nat.le_refl _,?_,?_⟩
      · intro p z
        obtain rfl := List.mem_singleton.mp z
        exact h
      intro l r t _ _ _ _ _
      exact ⟨(x,y),List.mem_cons_self,
        fun e => Nat.not_lt_of_ge (show l.length ≤ 0 by omega) (List.length_pos_of_mem e),
        fun e => Nat.not_lt_of_ge (show r.length ≤ 0 by omega) (List.length_pos_of_mem e)⟩
    exact ⟨[],Nat.zero_le _,fun _ e => (List.not_mem_nil e).elim,fun _ _ _ a b h => (ex ⟨a,b,h⟩).elim⟩
  | succ n ih =>
    by_cases ex : ∃ x y, E x y
    · obtain ⟨x,y,h⟩ := ex
      obtain ⟨u,ul,uo,ur⟩ := oneSide (fun a => E a y ∧ a ≠ x) n
      obtain ⟨v,vl,vo,vr⟩ := oneSide (fun b => E x b ∧ b ≠ y) n
      obtain ⟨w,wl,wo,wr⟩ := ih (fun a b => E a b ∧ a ≠ x ∧ b ≠ y)
      let s := (x,y) :: (u.map (fun a => (a,y)) ++ (v.map (fun b => (x,b)) ++ w))
      have mem (a b) : (a,b) ∈ s ↔
          (a = x ∧ b = y) ∨ (a ∈ u ∧ b = y) ∨ (b ∈ v ∧ a = x) ∨ (a,b) ∈ w := by
        simp only [s,List.mem_cons,List.mem_map,List.mem_append,Prod.mk.injEq]; grind
      refine ⟨s,?_,?_,?_⟩
      · simp only [s,List.length_cons,List.length_append,List.length_map]
        rw [Nat.succ_mul (n+1),Nat.mul_succ (n+1)]
        omega
      · rintro ⟨a,b⟩ z
        rcases (mem a b).mp z with ⟨rfl,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|t
        · exact h
        · exact (uo _ t).1
        · exact (vo _ t).1
        · exact (wo _ t).1
      intro l r t a b hab al br
      by_cases xl : x ∈ l
      · have short : (l.erase x).length + r.length ≤ n := by
          have := List.length_pos_of_mem xl
          rw [List.length_erase_of_mem xl]
          omega
        have ax : a ≠ x := fun e => al (e.symm ▸ xl)
        have al' : a ∉ l.erase x := fun e => al ((List.mem_erase_of_ne ax).mp e)
        by_cases by' : b = y
        · subst b
          obtain ⟨c,z,free⟩ := ur (l.erase x) (by omega) a ⟨hab,ax⟩ al'
          exact ⟨(c,y),(mem c y).mpr (.inr (.inl ⟨z,rfl⟩)),
            fun e => free ((List.mem_erase_of_ne (uo c z).2).mpr e),br⟩
        obtain ⟨⟨c,d⟩,z,free,k⟩ := wr _ _ short a b ⟨hab,ax,by'⟩ al' br
        exact ⟨(c,d),(mem c d).mpr (.inr (.inr (.inr z))),
          fun e => free ((List.mem_erase_of_ne (wo _ z).2.1).mpr e),k⟩
      by_cases yr : y ∈ r
      · have short : l.length + (r.erase y).length ≤ n := by
          have := List.length_pos_of_mem yr
          rw [List.length_erase_of_mem yr]
          omega
        have by' : b ≠ y := fun e => br (e.symm ▸ yr)
        have br' : b ∉ r.erase y := fun e => br ((List.mem_erase_of_ne by').mp e)
        by_cases ax : a = x
        · subst a
          obtain ⟨d,z,free⟩ := vr (r.erase y) (by omega) b ⟨hab,by'⟩ br'
          exact ⟨(x,d),(mem x d).mpr (.inr (.inr (.inl ⟨z,rfl⟩))),xl,
            fun e => free ((List.mem_erase_of_ne (vo d z).2).mpr e)⟩
        obtain ⟨⟨c,d⟩,z,k,free⟩ := wr _ _ short a b ⟨hab,ax,by'⟩ al br'
        exact ⟨(c,d),(mem c d).mpr (.inr (.inr (.inr z))),k,
          fun e => free ((List.mem_erase_of_ne (wo _ z).2.2).mpr e)⟩
      exact ⟨(x,y),List.mem_cons_self,xl,yr⟩
    exact ⟨[],Nat.zero_le _,fun _ e => (List.not_mem_nil e).elim,fun _ _ _ a b h => (ex ⟨a,b,h⟩).elim⟩

noncomputable def localList (E : Y → Y → Prop) (n : Nat) : List (Y × Y) :=
  (sampleExists E n).choose

theorem valid (E : Y → Y → Prop) (n : Nat) : Sample E n (localList E n) :=
  (sampleExists E n).choose_spec

def Distinct (U : List X) (f : X → Y × Y) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, (f x).1 = (f y).1 → x = y) ∧
  ∀ x ∈ U, ∀ y ∈ U, (f x).2 = (f y).2 → x = y

def Pairs (U : List X) (E : X → Y → Y → Prop) : Prop :=
  ∃ f : X → Y × Y, Distinct U f ∧ ∀ x ∈ U, E x (f x).1 (f x).2

def Test (U : List X) (s : X → List (Y × Y)) : Prop :=
  ∃ f : X → Y × Y, Distinct U f ∧ ∀ x ∈ U, f x ∈ s x

def budget (n : Nat) := 2*(n-1)

private theorem update {U : List X} (nd : U.Nodup) {x : X} (hx : x ∈ U)
    {E : X → Y → Y → Prop} {s : List (Y × Y)} (rep : Sample (E x) (budget U.length) s)
    {f : X → Y × Y} (df : Distinct U f) (ok : ∀ y ∈ U, E y (f y).1 (f y).2) :
    ∃ g, Distinct U g ∧ (∀ y ∈ U, E y (g y).1 (g y).2) ∧
      g x ∈ s ∧ ∀ y, y ≠ x → g y = f y := by
  let banned := fun k : Y × Y → Y => (U.erase x).map (fun t => k (f t))
  have avoids (k : Y × Y → Y)
      (inj : ∀ a ∈ U, ∀ b ∈ U, k (f a) = k (f b) → a = b) :
      k (f x) ∉ banned k := by
    intro u
    obtain ⟨a,ha,e⟩ := List.mem_map.mp u
    obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp ha
    exact ne (inj a mem x hx e)
  have size : (banned Prod.fst).length + (banned Prod.snd).length ≤ budget U.length := by
    simp only [banned,List.length_map,List.length_erase_of_mem hx,budget]
    omega
  obtain ⟨p,hp,l,r⟩ := rep.2.2 _ _ size _ _ (ok x hx) (avoids _ df.1) (avoids _ df.2)
  let g := fun y => if y = x then p else f y
  have changeAt : g x = p := ite_eq_left rfl
  have keep (y) (t : y ≠ x) : g y = f y := ite_eq_right t
  have check (k : Y × Y → Y)
      (inj : ∀ a ∈ U, ∀ b ∈ U, k (f a) = k (f b) → a = b)
      (free : k p ∉ banned k) :
      ∀ a ∈ U, ∀ b ∈ U, k (g a) = k (g b) → a = b := by
    intro a ha b hb e
    by_cases ax : a = x <;> by_cases bx : b = x
    · exact ax.trans bx.symm
    · rw [ax,changeAt,keep b bx] at e
      exact (free (List.mem_map.mpr ⟨b,nd.mem_erase_iff.mpr ⟨bx,hb⟩,e.symm⟩)).elim
    · rw [bx,changeAt,keep a ax] at e
      exact (free (List.mem_map.mpr ⟨a,nd.mem_erase_iff.mpr ⟨ax,ha⟩,e⟩)).elim
    · rw [keep a ax,keep b bx] at e
      exact inj _ ha _ hb e
  refine ⟨g,⟨check Prod.fst df.1 l,check Prod.snd df.2 r⟩,?_,changeAt.symm ▸ hp,keep⟩
  intro y hy
  by_cases z : y = x
  · rw [z,changeAt]
    exact rep.2.1 p hp
  · rw [keep y z]
    exact ok y hy

/-- Replacing one target at a time costs at most N−1 forbidden
arguments on each side. Any family of local samples suffices. -/
theorem testIff {U : List X} (nd : U.Nodup) {E : X → Y → Y → Prop}
    {s : X → List (Y × Y)} (samples : ∀ x ∈ U, Sample (E x) (budget U.length) (s x)) :
    Pairs U E ↔ Test U s := by
  constructor
  · rintro ⟨f,d,h⟩
    have loop (t : List X) : ∃ g, Distinct U g ∧ (∀ x ∈ U, E x (g x).1 (g x).2) ∧
        ∀ x ∈ U, x ∈ t → g x ∈ s x := by
      induction t with
      | nil => exact ⟨f,d,h,fun _ _ no => (List.not_mem_nil no).elim⟩
      | cons x t ih =>
        obtain ⟨g,dg,hg,u⟩ := ih
        by_cases hx : x ∈ U
        · obtain ⟨k,dk,hk,a,z⟩ := update (E := E) nd hx (samples x hx) dg hg
          refine ⟨k,dk,hk,?_⟩
          intro y hy t'
          by_cases e : y = x
          · subst y
            exact a
          rw [z y e]
          exact u y hy ((List.mem_cons.mp t').resolve_left e)
        refine ⟨g,dg,hg,?_⟩
        intro y hy t'
        exact u y hy ((List.mem_cons.mp t').resolve_left (fun e => hx (e ▸ hy)))
    obtain ⟨g,dg,_,u⟩ := loop U
    exact ⟨g,dg,fun x hx => u x hx hx⟩
  rintro ⟨f,d,h⟩
  exact ⟨f,d,fun x hx => (samples x hx).2.1 _ (h x hx)⟩

end Bi.Samples
