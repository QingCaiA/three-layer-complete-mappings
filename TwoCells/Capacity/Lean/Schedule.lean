import ExtendNet

namespace Compact.Steps
open Layers Lift Lift.S
open scoped Classical
variable {G : Type} [Grp G] {P : Nat → Nat → Prop} {a : Nat → Nat}
  {b : Nat → Nat → Nat} {q : Nat → Nat → G} {d : Nat → Nat → Nat → G}

def Done (r : Net G) (z : Triple G) :=
  Out r z.1 z.2.1 z.2.2 ∧ Right r z.1 z.2.1 z.2.2 ∧ Left r (asMid z)

theorem step (h : Grid.Support P) (link : Grid.Linked P a b) (cap : Grid.Wide P ∨ Plus P a)
    (z : Triple G) (r : {s // Good P a (op P a b q d) s}) :
    ∃ t : {s // Good P a (op P a b q d) s}, Ext r.val t.val ∧ Done t.val z := by
  obtain ⟨s,vs,es,i,g,m,j,y,u⟩ := takeLeft h cap r.property z.1 z.2.1 z.2.2
  obtain ⟨t,vt,et,k,w,L,v⟩ := takeRight h vs z.1 z.2.1 z.2.2
  obtain ⟨p,vp,ep,o⟩ := takeOutput link cap vt z.1 z.2.1 z.2.2
  exact ⟨⟨p,vp⟩,fun _ _ _ _ _ _ e => ep (et (es e)),o,
    ⟨k,w,L,ep v⟩,⟨i,g,m,j,y,ep (et u)⟩⟩

theorem stages (q : Nat → Nat → G) (d : Nat → Nat → Nat → G)
    (h : Grid.Support P) (link : Grid.Linked P a b) (cap : Grid.Wide P ∨ Plus P a)
    (cnt : ∃ num : G → Nat, Function.Injective num) :
    ∃ f : Nat → Net G, (∀ n, Good P a (op P a b q d) (f n)) ∧
      (∀ m n, m ≤ n → Ext (f m) (f n)) ∧ (∀ z, ∃ n, Done (f n) z) := by
  obtain ⟨num,hn⟩ := cnt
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
  let f : Nat → {r // Good P a (op P a b q d) r} :=
    Nat.rec ⟨_,empty _ cap⟩ (fun n g => (step h link cap (dec n) g).choose)
  have st (n) : Ext (f n).val (f (n+1)).val ∧ Done (f (n+1)).val (dec n) :=
    (step h link cap (dec n) (f n)).choose_spec
  refine ⟨fun n => (f n).val,fun n => (f n).property,?_,?_⟩
  · intro m n u
    induction u with
    | refl => exact fun _ _ _ _ _ _ t => t
    | step _ ih => exact fun _ _ _ _ _ _ t => (st _).1 (ih t)
  · intro a
    have z := (st (enc a)).2
    rw [decEnc] at z
    exact ⟨enc a + 1,z⟩

theorem requests (q : Nat → Nat → G) (d : Nat → Nat → Nat → G)
    (h : Grid.Support P) (link : Grid.Linked P a b) (cap : Grid.Wide P ∨ Plus P a)
    (cnt : ∃ num : G → Nat, Function.Injective num) :
    ∃ L R : Requests G, Unique L ∧ Unique R ∧
      (∀ i x l, Taken L (mid i x l)) ∧ (∀ j y m, Taken R (mid j y m)) ∧
      (∀ i g m, Place P i (L i g m)) ∧ (∀ i g m, ∃ j y, R i g m = mid j y m) ∧
      ∀ i g m, op P a b q d (L i g m) (R i g m) = mid i g m := by
  obtain ⟨f,v,u,c⟩ := stages q d h link cap cnt
  let E : Net G := fun i g m j y L => ∃ n, f n i g m j y L
  have both {i g m j y L t w n k z K} (a : E i g m j y L) (b : E t w n k z K) :
      ∃ r, f r i g m j y L ∧ f r t w n k z K := by
    obtain ⟨p,hp⟩ := a
    obtain ⟨r,hr⟩ := b
    exact ⟨max p r,u _ _ (Nat.le_max_left _ _) hp,u _ _ (Nat.le_max_right _ _) hr⟩
  have ex (i g m) : ∃ p : Nat × G × S G, E i g m p.1 p.2.1 p.2.2 := by
    obtain ⟨n,t⟩ := c (i,g,m)
    obtain ⟨j,y,L,e⟩ := t.1
    exact ⟨(j,y,L),n,e⟩
  let J := fun i g m => (ex i g m).choose.1
  let Y := fun i g m => (ex i g m).choose.2.1
  let L := fun i g m => (ex i g m).choose.2.2
  let R := fun i g m => mid (J i g m) (Y i g m) m
  have hit (i g m) : E i g m (J i g m) (Y i g m) (L i g m) := (ex i g m).choose_spec
  refine ⟨L,R,?_,?_,?_,?_,?_,fun _ _ _ => ⟨_,_,rfl⟩,?_⟩
  · intro i g m t w n eq
    have a := hit i g m
    rw [eq] at a
    obtain ⟨r,x,y⟩ := both a (hit t w n)
    exact (v r).left x y
  · intro i g m t w n eq
    obtain ⟨e,b,rfl⟩ := mid.inj eq
    have a := hit i g m
    rw [e,b] at a
    obtain ⟨r,x,y⟩ := both a (hit t w m)
    exact ⟨((v r).right x y).1,((v r).right x y).2,rfl⟩
  · intro i x l
    obtain ⟨n,t⟩ := c (i,x,l)
    obtain ⟨u,z,m,j,y,e⟩ := t.2.2
    obtain ⟨r,b,k⟩ := both (hit u z m) (show E u z m j y (mid i x l) from ⟨n,e⟩)
    exact ⟨u,z,m,((v r).out b k).2.2⟩
  · intro j y m
    obtain ⟨n,t⟩ := c (j,y,m)
    obtain ⟨i,g,K,e⟩ := t.2.1
    obtain ⟨r,b,k⟩ := both (hit i g m) (show E i g m j y K from ⟨n,e⟩)
    obtain ⟨e₁,e₂,_⟩ := (v r).out b k
    exact ⟨i,g,m,by unfold R; rw [e₁,e₂]⟩
  · intro i g m
    obtain ⟨n,e⟩ := hit i g m
    exact ((v n).ok e).1
  · intro i g m
    obtain ⟨n,e⟩ := hit i g m
    exact ((v n).ok e).2

end Compact.Steps
