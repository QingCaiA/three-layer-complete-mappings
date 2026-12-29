import Model

/-!
At each new first index i we protect a separate rich row for each
missing suffix. A protected row may serve *all* output group elements
of its suffix: it spends the left tag equal to the output tag and takes
a fresh right column. Conversely an arbitrary requested right element
is served at a fresh i, outside its protected rows.
-/

namespace Lift
open Layers Grid

namespace Tags

variable {G : Type} [Grp G] {P : Nat → Nat → Prop} {b : Nat → Nat → Nat}
  {q : Nat → Nat → G} {r s : TGraph G}

def Ext (r s : TGraph G) : Prop := ∀ ⦃i g m j y l x⦄, r i g m j y l x → s i g m j y l x

def put (r : TGraph G) (i : Nat) (g : G) (m j : Nat) (y : G) (l : Nat) (x : G) : TGraph G :=
  fun a h t k z d w => r a h t k z d w ∨
    a = i ∧ h = g ∧ t = m ∧ k = j ∧ z = y ∧ d = l ∧ w = x

def Reserved (P : Nat → Nat → Prop) (b : Nat → Nat → Nat) (r : TGraph G) (i : Nat) : Prop :=
  ∃ f, Grid.Vert.Supply P b f ∧
    ∀ m h t k z w, Gap b m → r i h t k z (f m) w → t = m ∧ w = h

structure Good (P : Nat → Nat → Prop) (b : Nat → Nat → Nat)
    (q : Nat → Nat → G) (r : TGraph G) : Prop where
  bound : ∃ n, ∀ ⦃i g m j y l x⦄, r i g m j y l x → i ≤ n ∧ j ≤ n
  ok : ∀ ⦃i g m j y l x⦄, r i g m j y l x → P l j ∧ x * q l j * y = g
  row : ∀ ⦃i g m j y l x k z d w⦄, r i g m j y l x → r i g m k z d w →
    j = k ∧ y = z ∧ l = d ∧ x = w
  col : ∀ ⦃i g m j y l x a h d w⦄, r i g m j y l x → r a h m j y d w → i = a ∧ g = h
  lab : ∀ ⦃i g m j y l x h t k z⦄, r i g m j y l x → r i h t k z l x → g = h ∧ m = t
  rare : ∀ ⦃i g m j y l x h t k z d w⦄, r i g m j y l x → r i h t k z d w →
    ¬ Gap b m → ¬ Gap b t → m = t ∧ g = h

structure Valid (P : Nat → Nat → Prop) (b : Nat → Nat → Nat)
    (q : Nat → Nat → G) (r : TGraph G) : Prop where
  good : Good P b q r
  spare : ∀ i, Reserved P b r i

theorem putGood (u : Good P b q r) (i : Nat) (g : G) (m j : Nat) (y : G)
    (l : Nat) (x : G) (p : P l j) (mul : x * q l j * y = g)
    (row : ∀ k z d w, ¬ r i g m k z d w) (col : ∀ a h d w, ¬ r a h m j y d w)
    (lab : ∀ h t k z, ¬ r i h t k z l x)
    (new : ¬ Gap b m → ∀ h t k z d w, ¬ r i h t k z d w) :
    Good P b q (put r i g m j y l x) := by
  constructor
  · obtain ⟨n,bd⟩ := u.bound
    refine ⟨n+i+j,?_⟩
    rintro a h t k z d w (v|⟨rfl,_,_,rfl,_⟩)
    · have := bd v
      omega
    · omega
  · rintro a h t k z d w (v|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)
    · exact u.ok v
    · exact ⟨p,mul⟩
  · rintro a h t k z d w k' z' d' w' (v|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) (e|e)
    · exact u.row v e
    · rcases e with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      exact False.elim (row _ _ _ _ v)
    · exact False.elim (row _ _ _ _ e)
    · rcases e with ⟨_,_,_,rfl,rfl,rfl,rfl⟩
      exact ⟨rfl,rfl,rfl,rfl⟩
  · rintro a h t k z d w a' h' d' w' (v|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) (e|e)
    · exact u.col v e
    · rcases e with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      exact False.elim (col _ _ _ _ v)
    · exact False.elim (col _ _ _ _ e)
    · exact ⟨e.1.symm,e.2.1.symm⟩
  · rintro a h t k z d w h' t' k' z' (v|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) (e|e)
    · exact u.lab v e
    · rcases e with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      exact False.elim (lab _ _ _ _ v)
    · exact False.elim (lab _ _ _ _ e)
    · exact ⟨e.2.1.symm,e.2.2.1.symm⟩
  · rintro a h t k z d w h' t' k' z' d' w' (v|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) (e|e) nt nt'
    · exact u.rare v e nt nt'
    · rcases e with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      exact False.elim (new nt' _ _ _ _ _ _ v)
    · exact False.elim (new nt _ _ _ _ _ _ e)
    · exact ⟨e.2.2.1.symm,e.2.1.symm⟩

theorem emptyValid (q : Nat → Nat → G) (e : Extra P b) :
    Valid P b q (fun _ _ _ _ _ _ _ => False) := by
  constructor
  · constructor
    · exact ⟨0,fun _ _ _ _ _ _ _ z => z.elim⟩
    · exact fun _ _ _ _ _ _ _ z => z.elim
    · exact fun _ _ _ _ _ _ _ _ _ _ _ z => z.elim
    · exact fun _ _ _ _ _ _ _ _ _ _ _ z => z.elim
    · exact fun _ _ _ _ _ _ _ _ _ _ _ z => z.elim
    · exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ z => z.elim
  · obtain ⟨f,h,_⟩ := Grid.Vert.avoid e 0
    exact fun _ => ⟨f,h,fun _ _ _ _ _ _ _ z => z.elim⟩

theorem addGap (u : Valid P b q r) (i : Nat) (g : G) (m : Nat) :
    ∃ s, Valid P b q s ∧ Ext r s ∧ (Gap b m → ∃ j y l x, s i g m j y l x) := by
  by_cases gap : Gap b m
  case neg => exact ⟨r,u,fun _ _ _ _ _ _ _ t => t,fun t => (gap t).elim⟩
  by_cases hit : ∃ j y l x, r i g m j y l x
  · exact ⟨r,u,fun _ _ _ _ _ _ _ t => t,fun _ => hit⟩
  obtain ⟨n,bd⟩ := u.good.bound
  obtain ⟨f,hf,hu⟩ := u.spare i
  obtain ⟨j,hj,p⟩ := hf.1 m gap n
  let y := Grp.inv (q (f m) j)
  have mul : g * q (f m) j * y = g := by
    unfold y
    rw [Grp.assoc,Grp.mul_inv,Grp.mul_one]
  have free (h t k z) (v : r i h t k z (f m) g) : False := by
    obtain ⟨et,eg⟩ := hu m h t k z g gap v
    rw [et,← eg] at v
    exact hit ⟨k,z,f m,g,v⟩
  have ok := putGood u.good i g m j y (f m) g p mul
    (fun k z d w v => hit ⟨k,z,d,w,v⟩)
    (fun _ _ _ _ v => Nat.not_lt_of_ge (bd v).2 hj) free (fun ng => (ng gap).elim)
  refine ⟨put r i g m j y (f m) g,⟨ok,?_⟩,fun _ _ _ _ _ _ _ v => .inl v,
    fun _ => ⟨j,y,f m,g,.inr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩⟩
  intro a
  by_cases eq : a = i
  · subst a
    refine ⟨f,hf,?_⟩
    rintro t h w k z x ht (v|⟨_,eg,em,_,_,el,ex⟩)
    · exact hu t h w k z x ht v
    · exact ⟨em.trans (hf.2 t m ht gap el).symm,ex.trans eg.symm⟩
  · obtain ⟨d,hd,du⟩ := u.spare a
    refine ⟨d,hd,?_⟩
    rintro t h w k z x ht (v|v)
    · exact du t h w k z x ht v
    · exact (eq v.1).elim

theorem addColumn (cols : ∀ j, ∃ l, P l j) (e : Extra P b)
    (u : Valid P b q r) (j : Nat) (y : G) (m : Nat) :
    ∃ s, Valid P b q s ∧ Ext r s ∧ ∃ i g l x, s i g m j y l x := by
  by_cases hit : ∃ i g l x, r i g m j y l x
  · exact ⟨r,u,fun _ _ _ _ _ _ _ t => t,hit⟩
  obtain ⟨n,bd⟩ := u.good.bound
  obtain ⟨l,p⟩ := cols j
  obtain ⟨f,hf,hv⟩ := Grid.Vert.avoid e l
  have fresh {a h t k z d w} (v : r a h t k z d w) : a ≠ n+1 :=
    Nat.ne_of_lt (Nat.lt_succ_of_le (bd v).1)
  have ok := putGood u.good (n+1) (q l j * y) m j y l Grp.one p
    (by rw [Grp.one_mul]) (fun _ _ _ _ t => fresh t rfl)
    (fun a h d w t => hit ⟨a,h,d,w,t⟩)
    (fun _ _ _ _ t => fresh t rfl) (fun _ _ _ _ _ _ _ t => fresh t rfl)
  refine ⟨put r (n+1) (q l j * y) m j y l Grp.one,⟨ok,?_⟩,fun _ _ _ _ _ _ _ v => .inl v,
    n+1,q l j * y,l,Grp.one,.inr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  intro a
  by_cases eq : a = n+1
  · refine ⟨f,hf,?_⟩
    rintro t h w k z x ht (v|⟨_,_,_,_,_,el,_⟩)
    · exact (fresh v eq).elim
    · exact (hv t ht el).elim
  · obtain ⟨d,hd,du⟩ := u.spare a
    refine ⟨d,hd,?_⟩
    rintro t h w k z x ht (v|v)
    · exact du t h w k z x ht v
    · exact (eq v.1).elim

def Done (b : Nat → Nat → Nat) (r : TGraph G) (a : Nat × G × Nat) : Prop :=
  (Gap b a.2.2 → ∃ j y l x, r a.1 a.2.1 a.2.2 j y l x) ∧
  (∃ i g l x, r i g a.2.2 a.1 a.2.1 l x)

theorem extendPair (h : Support P) (e : Extra P b) (a : Nat × G × Nat)
    (g : {r // Valid P b q r}) :
    ∃ t : {r // Valid P b q r}, Ext g.val t.val ∧ Done b t.val a := by
  obtain ⟨s,hs,u,x⟩ := addGap g.property a.1 a.2.1 a.2.2
  obtain ⟨t,ht,v,y⟩ := addColumn h.cols e hs a.1 a.2.1 a.2.2
  refine ⟨⟨t,ht⟩,fun _ _ _ _ _ _ _ z => v (u z),?_,y⟩
  intro gap
  obtain ⟨j,y,l,w,z⟩ := x gap
  exact ⟨j,y,l,w,v z⟩

theorem stages (q : Nat → Nat → G) (h : Support P) (e : Extra P b)
    (num : G → Nat) (hn : Function.Injective num) :
    ∃ f : Nat → TGraph G, (∀ n, Valid P b q (f n)) ∧
      (∀ m n, m ≤ n → Ext (f m) (f n)) ∧ (∀ a, ∃ n, Done b (f n) a) := by
  classical
  let enc := fun a : Nat × G × Nat => code (a.1,code (num a.2.1,a.2.2))
  have inj : Function.Injective enc := by
    rintro ⟨i,g,m⟩ ⟨j,y,t⟩ u
    simp only [enc,codeInjective.eq_iff,Prod.mk.injEq,hn.eq_iff] at u ⊢
    exact u
  let dec := fun n : Nat => if z : ∃ a, enc a = n then z.choose else (0,Grp.one,0)
  have decEnc (a : Nat × G × Nat) : dec (enc a) = a := by
    have k : ∃ t, enc t = enc a := ⟨a,rfl⟩
    unfold dec
    rw [dite_eq_left k]
    exact inj k.choose_spec
  let f : Nat → {r // Valid P b q r} :=
    Nat.rec ⟨_,emptyValid q e⟩ (fun n g => (extendPair h e (dec n) g).choose)
  have st (n) : Ext (f n).val (f (n+1)).val ∧ Done b (f (n+1)).val (dec n) :=
    (extendPair h e (dec n) (f n)).choose_spec
  refine ⟨fun n => (f n).val,fun n => (f n).property,?_,?_⟩
  · intro m n u
    induction u with
    | refl => exact fun _ _ _ _ _ _ _ t => t
    | step _ ih => exact fun _ _ _ _ _ _ _ t => (st _).1 (ih t)
  · intro a
    have z := (st (enc a)).2
    rw [decEnc] at z
    exact ⟨enc a + 1,z⟩

end Tags

theorem tagRouteCountable {G : Type} [Grp G] {P : Nat → Nat → Prop} {b : Nat → Nat → Nat}
    (q : Nat → Nat → G) (h : Support P) (e : Extra P b)
    (num : G → Nat) (hn : Function.Injective num) : ∃ E, TVertical P b q E := by
  obtain ⟨f,v,u,c⟩ := Tags.stages q h e num hn
  let E : TGraph G := fun i g m j y l x => ∃ n, f n i g m j y l x
  have both {i g m j y l x a h t k z d w} (s : E i g m j y l x) (r : E a h t k z d w) :
      ∃ n, f n i g m j y l x ∧ f n a h t k z d w := by
    obtain ⟨p,hp⟩ := s
    obtain ⟨n,hn⟩ := r
    exact ⟨max p n,u _ _ (Nat.le_max_left _ _) hp,u _ _ (Nat.le_max_right _ _) hn⟩
  refine ⟨E,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro i g m j y l x ⟨n,t⟩
    exact (v n).good.ok t
  · intro i g m j y l x k z d w a b
    obtain ⟨n,s,t⟩ := both a b
    exact (v n).good.row s t
  · intro i g m j y l x a h d w t r
    obtain ⟨n,s,t⟩ := both t r
    exact (v n).good.col s t
  · intro i g m j y l x h t k z a b
    obtain ⟨n,s,w⟩ := both a b
    exact (v n).good.lab s w
  · intro i g m j y l x h t k z d w a b p r
    obtain ⟨n,s,v'⟩ := both a b
    exact ((v n).good.rare s v' p r).symm
  · intro i g m hm
    obtain ⟨n,done⟩ := c (i,g,m)
    obtain ⟨j,y,l,x,t⟩ := done.1 hm
    exact ⟨j,y,l,x,n,t⟩
  · intro j y m
    obtain ⟨n,done⟩ := c (j,y,m)
    obtain ⟨i,g,l,x,t⟩ := done.2
    exact ⟨i,g,l,x,n,t⟩

theorem tagRoute {G : Type} [Grp G] [Numbered G] {P : Nat → Nat → Prop} {b : Nat → Nat → Nat}
    (q : Nat → Nat → G) (h : Support P) (e : Extra P b) : ∃ E, TVertical P b q E :=
  tagRouteCountable q h e tag tagInj

end Lift
