import Uniform
namespace Cell
open Bi Lift Layers
open scoped Classical
variable {G : Type} [Grp G] {A : Act G} {P : Nat → Nat → Prop} {Q : Nat → Nat → G}
  {I J D H : Nat → Prop} {a b : Nat}

structure Patch (P : Nat → Nat → Prop) (D H : Nat → Prop) (a b : Nat)
    : Prop extends Border P D H a b where
  finite : ∃ n, ∀ l j, P l j → ¬ H l → ¬ D j → l ≤ n ∧ j ≤ n

def First (P : Nat → Nat → Prop) (A : Act G) (D H : Nat → Prop) (i : Nat) :=
  D i ∨ ¬ Hit A i ∨ ∃ l, ¬ H l ∧ P l i
def Last (P : Nat → Nat → Prop) (A : Act G) (D H : Nat → Prop) (m : Nat) :=
  H m ∨ ¬ EndHit A m ∨ ∃ j, ¬ D j ∧ P m j

structure Closed (P : Nat → Nat → Prop) (A : Act G) (D H I J : Nat → Prop) : Prop where
  di : ∀ i, D i → I i
  hj : ∀ j, H j → J j
  support : ∀ l j, P l j → ¬ H l → ¬ D j → J l ∧ I j
  left : ∀ t j, A.dom t j → I (A.a t j) → I j
  right : ∀ t l, A.ran t l → J (A.b t l) → J l

theorem footprint (d : Patch P D H a b) (c : Law P Q A)
    (ux : Bdd (U A D)) (vy : Bdd (V A H)) (u : UniformL A) (v : UniformR A) :
    let I := First P A D H
    let J := Last P A D H
    Frame P A I J ∧ Closed P A D H I J ∧ Seal A D H := by
  intro I J
  obtain ⟨n,f⟩ := d.finite
  obtain ⟨x,vx⟩ := ux
  obtain ⟨y,vy'⟩ := vy
  obtain ⟨p,dp⟩ := d.sd.bound
  obtain ⟨q,hq⟩ := d.sh.bound
  have bi : Bdd I := by
    refine ⟨n+x+p,fun i z => ?_⟩
    by_cases a : D i
    · have := dp _ a; omega
    rcases z.resolve_left a with m|⟨l,r,t⟩
    · have := vx i ⟨a,m⟩; omega
    have := (f _ _ t r a).2; omega
  have bj : Bdd J := by
    refine ⟨n+y+q,fun i z => ?_⟩
    by_cases a : H i
    · have := hq _ a; omega
    rcases z.resolve_left a with m|⟨j,r,t⟩
    · have := vy' i ⟨a,m⟩; omega
    have := (f _ _ t a r).1; omega
  have hit (i) (z : ¬ I i) : Hit A i := Classical.byContradiction fun no => z (.inr (.inl no))
  have endh (m) (z : ¬ J m) : EndHit A m := Classical.byContradiction fun no => z (.inr (.inl no))
  have far (j l) (r : ¬ I j) (t : P l j) : H l :=
    Classical.byContradiction fun no => r (.inr (.inr ⟨l,no,t⟩))
  have near (l j) (r : ¬ J l) (t : P l j) : D j :=
    Classical.byContradiction fun no => r (.inr (.inr ⟨j,no,t⟩))
  have s : Seal A D H := by
    obtain ⟨i,bd⟩ := bi
    obtain ⟨m,be⟩ := bj
    have g : ¬ I (i+1) := fun t => by have := bd _ t; omega
    have h : ¬ J (m+1) := fun t => by have := be _ t; omega
    constructor
    · intro t j r a
      obtain ⟨w,_,z,e,_⟩ := fixedRight c (endIff.mp (endh _ h)) 0
      have y := ((c.link t (m+1) j).mp ⟨r,d.right _ _ a⟩).2
      rw [← (v w t _).2 z,e] at y
      exact near _ _ h y
    intro t l r a
    have y := ((c.link t l (i+1)).mpr ⟨r,d.left _ _ a⟩).2
    rw [((Single.atTop u t _ _).mp (selfReach c (hit _ g))).2] at y
    exact far _ _ g y
  have cl : Closed P A D H I J := by
    refine ⟨fun _ => Or.inl,fun _ => Or.inl,fun l j p h k =>
      ⟨.inr (.inr ⟨j,k,p⟩),.inr (.inr ⟨l,h,p⟩)⟩,?_,?_⟩
    · rintro t j r (a|a|⟨l,z,w⟩)
      · exact .inl (s.col _ _ r a)
      · exact (a ⟨t,j,r,rfl⟩).elim
      obtain ⟨k,y⟩ := (c.link t l j).mp ⟨r,w⟩
      exact .inr (.inr ⟨_,fun h => z (s.row t l k h),y⟩)
    rintro t l r (a|a|⟨j,z,w⟩)
    · exact .inl (s.row _ _ r a)
    · exact (a ⟨t,l,r,rfl⟩).elim
    obtain ⟨k,y⟩ := (c.link t l j).mpr ⟨r,w⟩
    exact .inr (.inr ⟨_,fun h => z (s.col t j k h),y⟩)
  obtain ⟨i,bd⟩ := id bi
  obtain ⟨m,be⟩ := id bj
  refine ⟨⟨⟨bi,hit,?_⟩,bj,fun _ z => endIff.mp (endh _ z),?_,?_,?_,?_,?_,?_⟩,cl,s⟩
  · rintro _ _ h k t r rfl; exact (k (cl.left t _ r h)).elim
  · intro j h
    obtain ⟨l,w,z⟩ := h m
    exact cl.di j (near _ _ (fun a => Nat.not_le_of_gt w (be _ a)) z)
  · intro l h
    obtain ⟨j,w,z⟩ := h i
    exact cl.hj l (far _ _ (fun a => Nat.not_le_of_gt w (bd _ a)) z)
  · exact fun l j h p n => ⟨n+1,Nat.lt_succ_self _,d.right _ _ (near l j h p)⟩
  · exact fun l j h p n => ⟨n+1,Nat.lt_succ_self _,d.left _ _ (far j l h p)⟩
  · obtain ⟨j,w⟩ := d.sd.one d.da
    exact fun l => ⟨j,cl.di j w,d.right _ _ w⟩
  rintro _ _ h k t r rfl; exact (k (cl.right t _ r h)).elim
end Cell
