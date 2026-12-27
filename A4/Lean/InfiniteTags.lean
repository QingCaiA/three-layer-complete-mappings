import Tags

/- With an infinite countable group all three middle roles can be exhausted
simultaneously. No top inputs need be used. -/
namespace Lift
open Layers

variable {G : Type} [Grp G]

structure FullRoute (P : Nat → Nat → Prop) (q : Nat → Nat → G) (E : TGraph G) : Prop where
  ok : ∀ ⦃i g m j y l x⦄, E i g m j y l x → P l j ∧ x * q l j * y = g
  row : ∀ ⦃i g m j y l x k z d w⦄, E i g m j y l x → E i g m k z d w →
    j = k ∧ y = z ∧ l = d ∧ x = w
  col : ∀ ⦃i g m j y l x a h d w⦄, E i g m j y l x → E a h m j y d w → i = a ∧ g = h
  lab : ∀ ⦃i g m j y l x h t k z⦄, E i g m j y l x → E i h t k z l x → g = h ∧ m = t
  allRow : ∀ i g m, ∃ j y l x, E i g m j y l x
  allCol : ∀ j y m, ∃ i g l x, E i g m j y l x

namespace Infinite
open Tags
variable {P : Nat → Nat → Prop} {q : Nat → Nat → G} {r : TGraph G} {num : G → Nat}

structure Safe (P : Nat → Nat → Prop) (q : Nat → Nat → G) (num : G → Nat) (r : TGraph G) :
    Prop where
  bound : ∃ n, ∀ ⦃i g m j y l x⦄, r i g m j y l x → i ≤ n ∧ m ≤ n ∧ num y ≤ n ∧ num x ≤ n
  ok : ∀ ⦃i g m j y l x⦄, r i g m j y l x → P l j ∧ x * q l j * y = g
  row : ∀ ⦃i g m j y l x k z d w⦄, r i g m j y l x → r i g m k z d w →
    j = k ∧ y = z ∧ l = d ∧ x = w
  col : ∀ ⦃i g m j y l x a h d w⦄, r i g m j y l x → r a h m j y d w → i = a ∧ g = h
  lab : ∀ ⦃i g m j y l x h t k z⦄, r i g m j y l x → r i h t k z l x → g = h ∧ m = t

theorem putSafe (u : Safe P q num r) (i : Nat) (g : G) (m j : Nat) (y : G)
    (l : Nat) (x : G) (p : P l j) (mul : x * q l j * y = g)
    (row : ∀ k z d w, ¬ r i g m k z d w) (col : ∀ a h d w, ¬ r a h m j y d w)
    (lab : ∀ h t k z, ¬ r i h t k z l x) :
    Safe P q num (put r i g m j y l x) := by
  constructor
  · obtain ⟨n,bd⟩ := u.bound
    refine ⟨n+i+m+num y+num x,?_⟩
    rintro a h t k z d w (v|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)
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

theorem empty (q : Nat → Nat → G) (num : G → Nat) :
    Safe P q num (fun _ _ _ _ _ _ _ => False) := by
  constructor
  · exact ⟨0,fun _ _ _ _ _ _ _ z => z.elim⟩
  · exact fun _ _ _ _ _ _ _ z => z.elim
  · exact fun _ _ _ _ _ _ _ _ _ _ _ z => z.elim
  · exact fun _ _ _ _ _ _ _ _ _ _ _ z => z.elim
  · exact fun _ _ _ _ _ _ _ _ _ _ _ z => z.elim

/-- Excluding bounded codes for both tags is compatible with any
prescribed output, with no commutativity assumption. -/
theorem freshPair (hn : Function.Injective num) (inf : ∃ y : Nat → G, Function.Injective y)
    (g u : G) (n : Nat) : ∃ x y, n < num x ∧ n < num y ∧ x * u * y = g := by
  classical
  obtain ⟨y,hy⟩ := inf
  let x := fun k => g * Grp.inv (u * y k)
  have prod (k) : x k * u * y k = g := by
    unfold x
    rw [Grp.assoc,Grp.assoc,Grp.inv_mul,Grp.mul_one]
  have recov (k) : Grp.inv (x k * u) * g = y k := by
    rw [← prod k,← Grp.assoc,Grp.inv_mul,Grp.one_mul]
  let prev := fun t => if h : ∃ k, num (y k) = t then h.choose else 0
  have back (k) : prev (num (y k)) = k := by
    have h : ∃ a, num (y a) = num (y k) := ⟨k,rfl⟩
    unfold prev
    rw [dite_eq_left h]
    exact hy (hn h.choose_spec)
  obtain ⟨b,hb⟩ := Grid.finiteBound prev n
  have inj : Function.Injective (fun k => num (x k)) := by
    intro i j e
    apply hy
    rw [← recov i,← recov j,hn e]
  obtain ⟨k,hk,hx⟩ := Grid.escapeBoth _ inj b n
  refine ⟨x k,y k,hx,?_,prod k⟩
  apply Nat.lt_of_not_ge
  intro le
  have := hb _ le
  rw [back] at this
  exact Nat.not_lt_of_ge this hk

theorem fillOutput (h : Grid.Support P) (hn : Function.Injective num)
    (inf : ∃ y : Nat → G, Function.Injective y)
    (u : Safe P q num r) (i : Nat) (g : G) (m : Nat) :
    ∃ s, Safe P q num s ∧ Ext r s ∧ ∃ j y l x, s i g m j y l x := by
  by_cases hit : ∃ j y l x, r i g m j y l x
  · exact ⟨r,u,fun _ _ _ _ _ _ _ t => t,hit⟩
  obtain ⟨n,bd⟩ := u.bound
  obtain ⟨l,p⟩ := h.cols 0
  obtain ⟨x,y,hx,hy,mul⟩ := freshPair hn inf g (q l 0) n
  have ok := putSafe u i g m 0 y l x p mul
    (fun k z d w v => hit ⟨k,z,d,w,v⟩)
    (fun _ _ _ _ v => Nat.not_lt_of_ge (bd v).2.2.1 hy)
    (fun _ _ _ _ v => Nat.not_lt_of_ge (bd v).2.2.2 hx)
  exact ⟨_,ok,fun _ _ _ _ _ _ _ t => .inl t,0,y,l,x,.inr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem fillRight (h : Grid.Support P) (u : Safe P q num r) (j : Nat) (y : G) (m : Nat) :
    ∃ s, Safe P q num s ∧ Ext r s ∧ ∃ i g l x, s i g m j y l x := by
  by_cases hit : ∃ i g l x, r i g m j y l x
  · exact ⟨r,u,fun _ _ _ _ _ _ _ t => t,hit⟩
  obtain ⟨n,bd⟩ := u.bound
  obtain ⟨l,p⟩ := h.cols j
  have ok := putSafe u (n+1) (q l j * y) m j y l Grp.one p
    (by rw [Grp.one_mul]) (fun _ _ _ _ t => Nat.not_succ_le_self _ (bd t).1)
    (fun a v d w t => hit ⟨a,v,d,w,t⟩) (fun _ _ _ _ t => Nat.not_succ_le_self _ (bd t).1)
  exact ⟨_,ok,fun _ _ _ _ _ _ _ t => .inl t,n+1,q l j * y,l,Grp.one,
    .inr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem fillLeft (h : Grid.Support P) (u : Safe P q num r) (i : Nat) (x : G) (l : Nat) :
    ∃ s, Safe P q num s ∧ Ext r s ∧ ∃ g m j y, s i g m j y l x := by
  by_cases hit : ∃ g m j y, r i g m j y l x
  · exact ⟨r,u,fun _ _ _ _ _ _ _ t => t,hit⟩
  obtain ⟨n,bd⟩ := u.bound
  obtain ⟨j,p⟩ := h.rows l
  have ok := putSafe u i (x * q l j) (n+1) j Grp.one l x p (Grp.mul_one _)
    (fun _ _ _ _ t => Nat.not_succ_le_self _ (bd t).2.1)
    (fun _ _ _ _ t => Nat.not_succ_le_self _ (bd t).2.1)
    (fun g m k z t => hit ⟨g,m,k,z,t⟩)
  exact ⟨_,ok,fun _ _ _ _ _ _ _ t => .inl t,x * q l j,n+1,j,Grp.one,
    .inr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

def Done (r : TGraph G) (a : Nat × G × Nat) : Prop :=
  (∃ j y l x, r a.1 a.2.1 a.2.2 j y l x) ∧
  (∃ i g l x, r i g a.2.2 a.1 a.2.1 l x) ∧
  (∃ g m j y, r a.1 g m j y a.2.2 a.2.1)

theorem extendTriple (h : Grid.Support P) (inf : ∃ y : Nat → G, Function.Injective y)
    (hn : Function.Injective num) (a : Nat × G × Nat) (g : {r // Safe P q num r}) :
    ∃ t : {r // Safe P q num r}, Ext g.val t.val ∧ Done t.val a := by
  obtain ⟨s,hs,u,j,y,l,x,r⟩ := fillOutput h hn inf g.property a.1 a.2.1 a.2.2
  obtain ⟨t,ht,v,i,w,d,z,c⟩ := fillRight h hs a.1 a.2.1 a.2.2
  obtain ⟨m,hm,k,f⟩ := fillLeft h ht a.1 a.2.1 a.2.2
  exact ⟨⟨m,hm⟩,fun _ _ _ _ _ _ _ b => k (v (u b)),⟨j,y,l,x,k (v r)⟩,⟨i,w,d,z,k c⟩,f⟩

theorem stages (q : Nat → Nat → G) (h : Grid.Support P)
    (inf : ∃ y : Nat → G, Function.Injective y)
    (num : G → Nat) (hn : Function.Injective num) :
    ∃ f : Nat → TGraph G, (∀ n, Safe P q num (f n)) ∧
      (∀ m n, m ≤ n → Ext (f m) (f n)) ∧ (∀ a, ∃ n, Done (f n) a) := by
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
  let f : Nat → {r // Safe P q num r} :=
    Nat.rec ⟨_,empty q num⟩ (fun n g => (extendTriple h inf hn (dec n) g).choose)
  have st (n) : Ext (f n).val (f (n+1)).val ∧ Done (f (n+1)).val (dec n) :=
    (extendTriple h inf hn (dec n) (f n)).choose_spec
  refine ⟨fun n => (f n).val,fun n => (f n).property,?_,?_⟩
  · intro m n u
    induction u with
    | refl => exact fun _ _ _ _ _ _ _ t => t
    | step _ ih => exact fun _ _ _ _ _ _ _ t => (st _).1 (ih t)
  · intro a
    have z := (st (enc a)).2
    rw [decEnc] at z
    exact ⟨enc a + 1,z⟩

end Infinite

theorem infiniteTriple {G : Type} [Grp G] {P : Nat → Nat → Prop}
    (q : Nat → Nat → G) (h : Grid.Support P) (cnt : Layers.Denumerable G) :
    ∃ E : TGraph G, FullRoute P q E ∧ ∀ i x l, ∃ g m j y, E i g m j y l x := by
  obtain ⟨⟨num,hn⟩,inf⟩ := cnt
  obtain ⟨f,v,u,c⟩ := Infinite.stages q h inf num hn
  let E : TGraph G := fun i g m j y l x => ∃ n, f n i g m j y l x
  have both {i g m j y l x a h t k z d w} (s : E i g m j y l x) (r : E a h t k z d w) :
      ∃ n, f n i g m j y l x ∧ f n a h t k z d w := by
    obtain ⟨p,hp⟩ := s
    obtain ⟨n,hn⟩ := r
    exact ⟨max p n,u _ _ (Nat.le_max_left _ _) hp,u _ _ (Nat.le_max_right _ _) hn⟩
  refine ⟨E,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rintro i g m j y l x ⟨n,t⟩
    exact (v n).ok t
  · intro i g m j y l x k z d w a b
    obtain ⟨n,s,t⟩ := both a b
    exact (v n).row s t
  · intro i g m j y l x a h d w t r
    obtain ⟨n,s,t⟩ := both t r
    exact (v n).col s t
  · intro i g m j y l x h t k z a b
    obtain ⟨n,s,w⟩ := both a b
    exact (v n).lab s w
  · intro i g m
    obtain ⟨n,done⟩ := c (i,g,m)
    obtain ⟨j,y,l,x,t⟩ := done.1
    exact ⟨j,y,l,x,n,t⟩
  · intro j y m
    obtain ⟨n,done⟩ := c (j,y,m)
    obtain ⟨i,g,l,x,t⟩ := done.2.1
    exact ⟨i,g,l,x,n,t⟩
  · intro i x l
    obtain ⟨n,done⟩ := c (i,x,l)
    obtain ⟨g,m,j,y,t⟩ := done.2.2
    exact ⟨g,m,j,y,n,t⟩

theorem infiniteTags {G : Type} [Grp G] {P : Nat → Nat → Prop}
    (q : Nat → Nat → G) (h : Grid.Support P) (cnt : Layers.Denumerable G) :
    ∃ E : TGraph G, FullRoute P q E := by
  obtain ⟨E,r,_⟩ := infiniteTriple q h cnt
  exact ⟨E,r⟩

end Lift
