import ClassificationCell
namespace Cell
open Bi Lift Layers
open scoped Classical

variable {G B : Type} [Grp G] {A : Act G} {P : Nat → Nat → Prop} {Q : Nat → Nat → G}
    {D H : Nat → Prop} {a b L J : Nat} {E : Prop}

theorem syncUniform (s : Shape P D H L J E) (d : Sz D a) (h : Sz H b)
    (c : Law P Q A) (ml : Many A) (mr : ManyR A)
    (u : UniformL A) (v : UniformR A) (e : E) : Hit A J ↔ EndHit A L := by
  let t : T := (0,0,0)
  have fl (i) (g : Hit A i) := (Single.atTop u t i i).mp (selfReach c g)
  have fr (m) (g : EndHit A m) : A.ran t m ∧ A.b t m=m := by
    obtain ⟨w,_,p,q,_⟩ := fixedRight c (endIff.mp g) 0
    exact ⟨(v _ _ _).1.mp p,((v w t m).2 p).symm.trans q⟩
  have w : P L J := (s.eq _ _).mpr (.inr (.inr ⟨e,rfl,rfl⟩))
  constructor
  · intro g
    obtain ⟨n,bd⟩ := d.bound
    obtain ⟨i,k,p⟩ := ml (n+J)
    obtain ⟨r,z⟩ := (c.link t L J).mp ⟨(fl _ g).1,by rw [(fl _ g).2]; exact w⟩
    rcases (s.eq _ _).mp z with rich|deep|j
    · have t' := ((c.link t L i).mpr ⟨r,(s.eq _ _).mpr (.inl rich)⟩).2
      rw [(fl _ p).2] at t'
      rcases ((s.eq _ _).mp t').resolve_left s.row with y|y
      · have := bd _ y; omega
      have := y.2.2; omega
    · exact (s.col deep).elim
    exact ⟨t,L,r,j.2.1⟩
  intro g
  obtain ⟨n,bd⟩ := h.bound
  obtain ⟨z,l,k,g'⟩ := mr (n+L)
  obtain ⟨r,p⟩ := (c.link t L J).mpr ⟨(fr _ g).1,by rw [(fr _ g).2]; exact w⟩
  rcases ((s.eq _ _).mp p).resolve_left s.row with deep|j
  · have t' := ((c.link t (A.b z l) J).mp ⟨r,(s.eq _ _).mpr (.inr (.inl deep))⟩).2
    rw [(fr _ ⟨z,l,g',rfl⟩).2] at t'
    rcases (s.eq _ _).mp t' with y|y|y
    · have := bd _ y; omega
    · exact (s.col y).elim
    have := y.2.1; omega
  exact ⟨t,J,r,j.2.2⟩

theorem uniformTight (nw : ¬ Grid.Wide P) (c : Law P Q A) (u : UniformL A) :
    ¬ Strict P A := by
  intro h
  obtain ⟨n,inside,reach⟩ := Single.tail nw (strictHall h)
  let X := fun i => i<n+1
  obtain ⟨f,g,k⟩ := h X ⟨n,fun i a => Nat.le_of_lt_succ a⟩ 0
  have closed (i) (w : X i) : X (f i) := by
    rcases (g i w).1 with d|⟨j,m,r⟩
    · exact Nat.lt_succ_of_lt (inside _ d)
    by_cases z : f i < n
    · exact Nat.lt_succ_of_lt z
    have a := (Single.atTop u (0,0,0) j (f i)).mp r
    have b := (Single.atTop u (0,0,0) _ _).mp (selfReach c (reach _ (Nat.le_of_not_gt z)))
    exact a.2.symm.trans b.2 ▸ m
  obtain ⟨i,w,e⟩ := Single.full (n := n+1) closed k 0 (by omega)
  exact (g i w).2 e

variable [Numbered G] [Numbered B] {o : B}

theorem largeRight (h : Grid.Support P) (nw : ¬ Grid.Wide P) (c : Law P Q A)
    (u : UniformL A) (cm : HasCM (Floor.mul o P Q A)) : ManyR A := by
  apply Classical.byContradiction
  intro no
  have t := ((horizontalIff h c (fewGaps no)).mp ((Floor.bridge o).mp cm)).resolve_left nw
  exact uniformTight nw c u (t.2.resolve_left no)

theorem largeLeft (h : Grid.Support P) (nw : ¬ Grid.Wide P) (c : Law P Q A)
    (u : UniformR A) (cm : HasCM (Floor.mul o P Q A)) : Many A := by
  obtain ⟨C⟩ := Compact.Transpose.pairing
  have t := largeRight (Compact.Transpose.supports h) (fun z => nw (Mirror.wide.mp z))
    (Mirror.law C c) (fun t s j => u _ _ j) ((Mirror.finiteCM C o o).mp cm)
  intro n
  obtain ⟨r,l,k,p⟩ := t n
  exact ⟨_,k,Mirror.swapT C r,l,p,rfl⟩

theorem uniformCell (o : B) (t : Shape P D H L J E) (d : Sz D a) (h : Sz H b)
    (da : 0<a) (hb : 0<b) (c : Law P Q A) (u : UniformL A) (v : UniformR A) :
    HasCM (Floor.mul o P Q A) ↔ Many A ∧ ManyR A ∧ Test A D H J E a b := by
  have s := t.border d h da hb
  constructor
  · intro cm
    have ml := largeLeft s.support s.nw c v cm
    have mr := largeRight s.support s.nw c u cm
    exact ⟨ml,mr,necessary t d h c ml mr (syncUniform t d h c ml mr u v) cm⟩
  rintro ⟨ml,mr,ok⟩
  exact (classification o t d h da hb c ml mr (syncUniform t d h c ml mr u v)).mpr ok

theorem commonCell (o : B) (t : Shape P D H L J E) (d : Sz D a) (h : Sz H b)
    (da : 0<a) (hb : 0<b) (c : Law P Q A) (w : Window.Common A) :
    HasCM (Floor.mul o P Q A) ↔ Many A ∧ ManyR A ∧ Test A D H J E a b := by
  apply uniformCell o t d h da hb c
  · intro t s j
    obtain ⟨p,q,_⟩ := w t s
    rw [p,q]; simp
  intro t s j
  obtain ⟨_,_,_,p,q,_⟩ := w t s
  rw [p,q]; simp

theorem cross (o : B) (s : ∀ l j, P l j ↔ H l ∨ D j) (d : Sz D a) (h : Sz H b)
    (da : 0<a) (hb : 0<b) (c : Law P Q A) (ml : Many A) (mr : ManyR A) :
    HasCM (Floor.mul o P Q A) ↔
    ∀ X Y r s, Sz X r → Sz Y s → (∀ i, X i → U A D i) → (∀ m, Y m → V A H m) → r*s ≤ a*b := by
  obtain ⟨x,u⟩ := d.bound
  obtain ⟨y,v⟩ := h.bound
  have t : Shape P D H (y+1) (x+1) False :=
    ⟨fun w => by have := u _ w; omega,fun w => by have := v _ w; omega,
      fun i j => by simp [s]⟩
  simpa [Test,bonus] using classification o t d h da hb c ml mr (fun e => e.elim)
end Cell
