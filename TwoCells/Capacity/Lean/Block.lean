import Action
import Cancel

namespace Bi
open Lift Lift.S Layers Lift.Count
open scoped Classical

variable {G : Type} [Grp G] [Numbered G] {P : Nat → Nat → Prop} {q : Nat → Nat → G}
  {A : Act G}

namespace Block

def first : S G → Nat
  | mid i _ _ => i
  | _ => 0

def rowTag : S G → Nat × G
  | mid _ g m => (m,g)
  | _ => (0,Grp.one)

theorem cannotAdd {E : Nat → Prop} (bd : ∃ r, ∀ m, E m → m ≤ r)
    {m : Nat} (no : ¬ E m) (h : FitsIn (fun i => E i ∨ i = m) E) : False := by
  obtain ⟨f,into,inj⟩ := h
  obtain ⟨X,nd,mem⟩ := enumerate bd
  have hx : (m :: X).Nodup := List.nodup_cons.mpr ⟨fun t => no ((mem m).mp t),nd⟩
  have spec (i) (hi : i ∈ m :: X) : E i ∨ i = m := by
    rcases List.mem_cons.mp hi with eq | t
    · exact .inr eq
    · exact .inl ((mem i).mp t)
  have unique : ((m :: X).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem
      (fun {_ _} u v ne eq => ne (inj _ _ (spec _ u) (spec _ v) eq)) hx
  have within : (m :: X).map f ⊆ X := by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
    exact (mem _).mpr (into _ (spec t ht))
  have le := unique.length_le_of_subset within
  simp only [List.length_map,List.length_cons] at le
  exact Nat.not_succ_le_self _ le

theorem escape {f : S G → S G} (hf : Function.Bijective f)
    (hp : Function.Bijective (fun x => prod P q A x (f x))) (m B D : Nat)
    (miss : ∀ t j, B < j → A.dom t j → A.a t j ≤ D) :
    ∃ i l v g j, D < i ∧ B < j ∧ P l j ∧
      prod P q A (mid i v l) (f (mid i v l)) = mid i g m := by
  let pre := fun z => (hp.2 z).choose
  have out (z) : prod P q A (pre z) (f (pre z)) = z := (hp.2 z).choose_spec
  obtain ⟨C,bd⟩ := boundBox (fun i n g => first (f (pre (mid i g n)))) D m
  let j := max B C + 1
  have jb : B < j := by unfold j; omega
  obtain ⟨x,hx⟩ := hf.2 (mid j Grp.one m)
  have good : prod P q A x (mid j Grp.one m) ≠ base := by
    intro e
    obtain ⟨y,r⟩ := hf.2 base
    have hy : prod P q A y (f y) = base := by rw [r]; cases y <;> rfl
    rw [← hx] at e
    have z := hx.symm.trans ((congrArg f (hp.1 (e.trans hy.symm))).trans r)
    cases z
  have val : ∃ i g, prod P q A x (mid j Grp.one m) = mid i g m := by
    cases x <;> simp [prod,base] at good ⊢ <;> simp [good]
  obtain ⟨i,g,e⟩ := val
  rw [← hx] at e
  have large : D < i := by
    apply Nat.lt_of_not_ge
    intro le
    have t := bd i m g le (Nat.le_refl _)
    have z := hp.1 ((out _).trans e.symm)
    rw [z,hx] at t
    change j ≤ C at t
    unfold j at t
    omega
  have loc : ∃ l v, x = mid i v l ∧ P l j := by
    rw [hx] at e
    cases x with
    | bot _ _ _ => cases e
    | top a b c =>
      simp [prod,base] at good
      rw [prod,ite_eq_left good] at e
      have z := miss (a,b,c) j jb good
      rw [(mid.inj e).1] at z
      exact (Nat.not_lt_of_ge z large).elim
    | mid a v l =>
      simp [prod,base] at good
      rw [prod,ite_eq_left good] at e
      exact ⟨l,v,by rw [← (mid.inj e).1],good⟩
  obtain ⟨l,v,rfl,p⟩ := loc
  exact ⟨i,l,v,g,j,large,jb,p,e⟩

/-- For any finite collection of suffixes, all sufficiently large first
coordinates missed on the tail of the left action admit a simultaneous
injection of their labelled targets into rich rows or right preimages. -/
theorem load {E F : Nat → Prop} {r : Nat} (bd : ∀ m, E m → m ≤ r)
    (back : ∀ t l, A.ran t l → E (A.b t l) → F l)
    {B : Nat} (rich : ∀ j l, B < j → P l j → F l)
    {f : S G → S G} (hf : Function.Bijective f)
    (hp : Function.Bijective (fun x => prod P q A x (f x))) :
    ∃ D, ∀ i, D < i → (∀ t j, B < j → A.dom t j → A.a t j ≠ i) →
      ∃ p : Nat × G → Nat × G, Labels E F p ∧ ∀ z, E z.1 →
        prod P q A (mid i (p z).2 (p z).1) (f (mid i (p z).2 (p z).1)) = mid i z.2 z.1 := by
  let out := fun x => prod P q A x (f x)
  let pre := fun y => (hf.2 y).choose
  have right (y) : f (pre y) = y := (hf.2 y).choose_spec
  obtain ⟨D,bound⟩ := boundBox (fun j m w => first (out (pre (mid j w m)))) B r
  refine ⟨D,?_⟩
  intro i large miss
  let x := fun z : Nat × G => (hp.2 (mid i z.2 z.1)).choose
  have ex (z) : out (x z) = mid i z.2 z.1 := (hp.2 _).choose_spec
  let p := fun z => rowTag (x z)
  have step (u : S G) (m : Nat) (g : G) (ok : E m)
      (e : prod P q A u (f u) = mid i g m) : ∃ l v, u = mid i v l ∧ F l := by
    have long (j : Nat) (w : G) (hy : f u = mid j w m) : B < j := by
      apply Nat.lt_of_not_ge
      intro le
      have t := bound j m w le (bd m ok)
      have eq := hf.1 ((right _).trans hy.symm)
      change out u = mid i g m at e
      rw [eq,e] at t
      exact Nat.not_lt_of_ge t large
    generalize hy : f u = y at e
    cases u <;> cases y <;> simp [prod,base] at e
    · rename_i a b c j w n
      split at e
      case isFalse => cases e
      rename_i hd
      obtain ⟨hi,_,hn⟩ := mid.inj e
      rw [hn] at hy
      exact (miss (a,b,c) j (long j w hy) hd hi).elim
    · rename_i a v l t b c
      split at e
      case isFalse => cases e
      rename_i hd
      obtain ⟨rfl,_,rfl⟩ := mid.inj e
      exact ⟨l,v,rfl,back (t,b,c) l hd ok⟩
    · rename_i a v l j w n
      split at e
      case isFalse => cases e
      rename_i h
      obtain ⟨rfl,_,rfl⟩ := mid.inj e
      exact ⟨l,v,rfl,rich j l (long j w hy) h⟩
  have loc (z : Nat × G) (t : E z.1) : F (p z).1 ∧ x z = mid i (p z).2 (p z).1 := by
    obtain ⟨l,v,e,h⟩ := step (x z) z.1 z.2 t (ex z)
    unfold p
    rw [e]
    exact ⟨h,rfl⟩
  refine ⟨p,⟨fun z t => (loc z t).1,?_⟩,?_⟩
  · intro z w u v eq
    have e := (loc z u).2
    rw [eq] at e
    have eqo := (ex z).symm.trans ((congrArg out (e.trans (loc w v).2.symm)).trans (ex w))
    exact congrArg rowTag eqo
  · intro z t
    rw [← (loc z t).2]
    exact ex z

end Block

/-- Simultaneous suffix capacity. On the right we may pool the preimages
of an arbitrary finite set under every defined right action. -/
theorem suffixCapacity (nw : ¬ Grid.Wide P)
    (miss : ∀ d, ∃ i, d < i ∧ ∀ t j, A.dom t j → A.a t j ≠ i)
    (cm : HasCM (prod P q A)) (E : Nat → Prop) (bd : ∃ r, ∀ m, E m → m ≤ r) :
    FitsIn E (fun l => Grid.Rich P l ∨ ∃ t, A.ran t l ∧ E (A.b t l)) := by
  let F := fun l => Grid.Rich P l ∨ ∃ t, A.ran t l ∧ E (A.b t l)
  obtain ⟨r,h⟩ := bd
  obtain ⟨f,hf,hp⟩ := cm
  obtain ⟨b,_,rich,_⟩ := Grid.narrow (Grid.transposeNarrow nw)
  obtain ⟨D,load⟩ := Block.load (F := F) h (fun t _ u v => .inr ⟨t,u,v⟩)
    (fun j l hj u => .inl (rich j l hj u)) hf hp
  obtain ⟨i,big,u⟩ := miss D
  obtain ⟨p,map,_⟩ := load i big (fun t j _ => u t j)
  obtain ⟨k,limit⟩ := boundBox (fun m _ g => (p (m,g)).1) r 0
  have tight : Labels E (fun l => F l ∧ l ≤ k) p :=
    ⟨fun z v => ⟨map.1 z v,limit _ 0 _ (h _ v) (Nat.le_refl _)⟩,map.2⟩
  obtain ⟨a,into,inj⟩ := (cancel ⟨r,h⟩ ⟨k,fun _ t => t.2⟩ tight).1
  exact ⟨a,fun m t => (into m t).1,inj⟩

theorem obstruction (nw : ¬ Grid.Wide P)
    (small : ∃ n k, ∀ t j, n < j → A.dom t j → A.a t j ≤ k)
    {E : Nat → Prop} (bd : ∃ r, ∀ m, E m → m ≤ r)
    (allRich : ∀ l, Grid.Rich P l → E l)
    (closed : ∀ t l, A.ran t l → E (A.b t l) → E l) : ¬ HasCM (prod P q A) := by
  rintro ⟨f,hf,hp⟩
  obtain ⟨n,k,h⟩ := small
  obtain ⟨r,limit⟩ := bd
  obtain ⟨b,_,rich,_⟩ := Grid.narrow (Grid.transposeNarrow nw)
  have deep (j l : Nat) (hj : max n b < j) (p : P l j) : E l :=
    allRich l (rich j l (by omega) p)
  obtain ⟨D,load⟩ := Block.load limit closed deep hf hp
  obtain ⟨i,l,v,g,j,hi,hj,p,e⟩ := Block.escape hf hp (r+1) (max n b) (max k D)
    (fun t j hj u => Nat.le_trans (h t j (by omega) u) (Nat.le_max_left _ _))
  obtain ⟨π,map,eq⟩ := load i (by omega)
    (fun t j hj u => Nat.ne_of_lt (Nat.lt_of_le_of_lt (h t j (by omega) u) (by omega)))
  have no : ¬ E (r+1) := fun he => Nat.not_succ_le_self _ (limit _ he)
  have fresh (z : Nat × G) (t : E z.1) : π z ≠ (l,v) := by
    intro a
    have w := eq z t
    rw [a] at w
    have z1 : z.1 = r+1 := (mid.inj (w.symm.trans e)).2.2
    exact no (z1 ▸ t)
  have finite : ∃ s, ∀ m, E m → m ≤ s := ⟨r,limit⟩
  exact Block.cannotAdd finite no ((cancel finite finite map).2 (l,v) (deep j l hj p) fresh (r+1))

theorem blocked (nw : ¬ Grid.Wide P)
    (small : ∃ k, ∀ t j, A.dom t j → A.a t j ≤ k)
    (tail : ∃ r, ∀ t l, r < l → A.ran t l → A.b t l = l) : ¬ HasCM (prod P q A) := by
  obtain ⟨r,h⟩ := tail
  obtain ⟨k,s⟩ := small
  obtain ⟨_,b,_,rich⟩ := Grid.narrow (Grid.transposeNarrow nw)
  refine obstruction nw ⟨0,k,fun t j _ => s t j⟩ (E := fun m => m ≤ max b r)
    ⟨max b r,fun _ u => u⟩ (fun l u => Nat.le_trans (Nat.le_of_lt (rich l u))
      (Nat.le_max_left _ _)) ?_
  intro t l u le
  by_cases v : r < l
  · rw [h t l v u] at le
    exact le
  · omega

end Bi
