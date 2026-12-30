import Residual
import Models
namespace Cell
open Bi Lift Layers
open scoped Classical
variable {G B : Type} [Grp G] [Numbered G] [Numbered B] {A : Act G}
    {P : Nat → Nat → Prop} {Q : Nat → Nat → G} {a b : Nat}
    {D H : Nat → Prop} {o : B}

omit [Numbered G] in
theorem patchSeal (d : Patch P D H a b) (c : Law P Q A) (ml : Many A) (mr : ManyR A)
    (u : UniformL A) (v : UniformR A) :
    Seal A D H ∧ (∀ i, Grid.Deep P i → D i) ∧ (∀ m, Grid.Rich P m → H m) := by
  obtain ⟨n,f⟩ := d.finite
  obtain ⟨p,dp⟩ := d.sd.bound
  obtain ⟨q,hq⟩ := d.sh.bound
  have l (m j) (z : n+q<m) (w : P m j) : D j := by
    have nh : ¬ H m := fun t => by have := hq _ t; omega
    exact Classical.byContradiction fun h => by have := (f m j w nh h).1; omega
  have r (m j) (z : n+p<j) (w : P m j) : H m := by
    have nd : ¬ D j := fun t => by have := dp _ t; omega
    exact Classical.byContradiction fun h => by have := (f m j w h nd).2; omega
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro t j k a
    obtain ⟨w,m,b,h⟩ := mr (n+q)
    have y := ((c.link t (A.b w m) j).mp ⟨k,d.right _ _ a⟩).2
    obtain ⟨s,_,z,e,_⟩ := fixedRight c (endIff.mp ⟨w,m,h,rfl⟩) 0
    rw [← (v s t _).2 z,e] at y
    exact l _ _ b y
  · intro t m k a
    obtain ⟨i,b,h⟩ := ml (n+p)
    have y := ((c.link t m i).mpr ⟨k,d.left _ _ a⟩).2
    rw [((Single.atTop u t _ _).mp (selfReach c h)).2] at y
    exact r _ _ b y
  · intro i h
    obtain ⟨m,k,w⟩ := h (n+q)
    exact l m _ k w
  intro m h
  obtain ⟨j,k,w⟩ := h (n+p)
  exact r _ _ k w

theorem infiniteV (d : Patch P D H a b) (c : Law P Q A)
    (u : UniformL A) (v : UniformR A) (g : ¬ Bdd (V A H)) (cm : HasCM (Floor.mul o P Q A)) :
    ∀ i, ¬ U A D i := by
  obtain ⟨s,deep,_⟩ := patchSeal d c (largeLeft d.support d.nw c v cm)
    (largeRight d.support d.nw c u cm) u v
  have gap : Gaps A := by
    intro n
    apply Classical.byContradiction
    intro no
    exact g ⟨n,fun i w => Nat.le_of_not_gt fun k => no ⟨i,k,
      Classical.byContradiction fun p => w.2 (endIff.mpr p)⟩⟩
  have hall := (((horizontalIff d.support c gap).mp ((Floor.bridge o).mp cm)).resolve_left d.nw).1
  intro i w
  have sz := d.sd.extra i w.1
  obtain ⟨f,a,t⟩ := hall _ sz.bound
  have le := sz.compare d.sd (f := f) ⟨fun j h => by
    rcases a j h with z|⟨k,r,p⟩
    · exact deep _ z
    obtain ⟨b,_,u,e⟩ := p 0
    exact s.col _ _ u (e.symm ▸ r.resolve_right (fun eq => w.2 (eq ▸ reaches p))),t⟩
  omega

theorem infiniteU (d : Patch P D H a b) (c : Law P Q A)
    (u : UniformL A) (v : UniformR A) (g : ¬ Bdd (U A D)) (cm : HasCM (Floor.mul o P Q A)) :
    ∀ i, ¬ V A H i := by
  obtain ⟨C⟩ := Compact.Transpose.pairing
  obtain ⟨n,f⟩ := d.finite
  have opp : Patch (Compact.Transpose.flip P) H D b a :=
    ⟨⟨d.sh,d.sd,d.hb,d.da,fun _ _ => d.right _ _,fun _ _ => d.left _ _,
      fun z => d.nw (Mirror.wide.mp z)⟩,n,fun _ _ w h k => (f _ _ w k h).symm⟩
  have bdd : ¬ Bdd (V (Mirror.act C A) D) := by
    rintro ⟨n,w⟩
    exact g ⟨n,fun i z => w i ⟨z.1,fun h => endIff.mp h ((Mirror.miss C i).mpr z.2)⟩⟩
  have deny := infiniteV opp (Mirror.law C c) (fun t s j => v _ _ j) (fun t s j => u _ _ j)
    bdd ((Mirror.finiteCM C o o).mp cm)
  intro i z
  exact deny i ⟨z.1,fun h => z.2 (endIff.mpr ((Mirror.hit C i).mp h))⟩

def CheckPatch (P : Nat → Nat → Prop) (Q : Nat → Nat → G) (A : Act G)
    (D H : Nat → Prop) (a b : Nat) :=
  Many A ∧ ManyR A ∧
  ((∀ i, ¬ U A D i) ∨ (∀ m, ¬ V A H m) ∨
    (Bdd (U A D) ∧ Bdd (V A H) ∧
    Certificate P Q A (First P A D H) (Last P A D H) D H a b))

theorem allPatches (o : B) (d : Patch P D H a b) (c : Law P Q A) (w : Window.Common A) :
    HasCM (Floor.mul o P Q A) ↔ CheckPatch P Q A D H a b := by
  have u : UniformL A := by
    intro t s j; obtain ⟨p,q,_⟩ := w t s; rw [p,q]; simp
  have v : UniformR A := by
    intro t s j; obtain ⟨_,_,_,p,q,_⟩ := w t s; rw [p,q]; simp
  constructor
  · intro cm
    refine ⟨largeLeft d.support d.nw c v cm,largeRight d.support d.nw c u cm,?_⟩
    by_cases x : Bdd (U A D)
    · by_cases y : Bdd (V A H)
      · exact .inr (.inr ⟨x,y,(patchIff o d c x y w).mp cm⟩)
      exact .inl (infiniteV d c u v y cm)
    exact .inr (.inl (infiniteU d c u v x cm))
  rintro ⟨ml,mr,l|r|⟨x,y,h⟩⟩
  · exact noMissLeft o d.toBorder c mr l
  · exact noMissRight o d.toBorder c ml r
  exact (patchIff o d c x y w).mpr h

/-- Same operation and bottom, two independent structural descriptions. -/
theorem result (o : B) (d : Patch P D H a b) (c : Law P Q A) (w : Window.Common A) :
    (HasCM (Floor.mul o P Q A) ↔ CheckPatch P Q A D H a b) ∧
    (∀ L J E, Shape P D H L J E →
      ((∃ f : Compact.F G B → Compact.F G B, Function.Bijective f ∧
        Function.Bijective (fun x => Floor.mul o P Q A x (f x))) ↔
        Many A ∧ ManyR A ∧ Test A D H J E a b)) :=
  ⟨allPatches o d c w,fun _ _ _ t => commonCell o t d.sd d.sh d.da d.hb c w⟩

end Cell
