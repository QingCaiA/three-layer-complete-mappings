import Board
namespace Cell
open Lift Lift.S Bi Layers
open scoped Classical

variable {G B : Type} [Grp G] {A : Act G} {P : Nat → Nat → Prop} {Q : Nat → Nat → G}
    {D H X Y : Nat → Prop} {a b p q L J : Nat} {E : Prop}

def EndHit (A : Act G) (m : Nat) := ∃ t l, A.ran t l ∧ A.b t l = m
omit [Grp G] in
theorem endIff {m} : EndHit A m ↔ ¬ MissEnd A m := by
  unfold EndHit MissEnd
  exact ⟨by rintro ⟨t,l,d,e⟩ u; exact u t l d e,
    fun u => Classical.byContradiction fun h => u fun t l d e => h ⟨t,l,d,e⟩⟩

def U (A : Act G) (D : Nat → Prop) (i : Nat) := ¬ D i ∧ ¬ Hit A i
def V (A : Act G) (H : Nat → Prop) (m : Nat) := ¬ H m ∧ ¬ EndHit A m

structure Shape (P : Nat → Nat → Prop) (D H : Nat → Prop) (L J : Nat) (E : Prop) : Prop where
  col : ¬ D J
  row : ¬ H L
  eq : ∀ l j, P l j ↔ H l ∨ D j ∨ (E ∧ l=L ∧ j=J)

structure Border (P : Nat → Nat → Prop) (D H : Nat → Prop) (a b : Nat) : Prop where
  sd : Sz D a
  sh : Sz H b
  da : 0 < a
  hb : 0 < b
  left : ∀ l j, H l → P l j
  right : ∀ l j, D j → P l j
  nw : ¬ Grid.Wide P

theorem Border.support (s : Border P D H a b) : Grid.Support P := by
  obtain ⟨l,u⟩ := s.sh.one s.hb
  obtain ⟨j,v⟩ := s.sd.one s.da
  exact ⟨fun i => ⟨l,s.left _ _ u⟩,fun m => ⟨j,s.right _ _ v⟩⟩

theorem Shape.border (s : Shape P D H L J E) (d : Sz D a) (h : Sz H b) (u : 0<a) (v : 0<b) :
    Border P D H a b := by
  refine ⟨d,h,u,v,fun l j t => (s.eq l j).mpr (.inl t),
    fun l j t => (s.eq l j).mpr (.inr (.inl t)),?_⟩
  obtain ⟨x,bx⟩ := d.bound
  obtain ⟨y,by'⟩ := h.bound
  intro z
  obtain ⟨l,j,r,t,k⟩ := z (x+y+L)
  rcases (s.eq l j).mp k with w|w|⟨_,e,_⟩
  · have := by' _ w; omega
  · have := bx _ w; omega
  omega

theorem Shape.exactAxes (s : Shape P D H L J E) (d : Sz D a) (h : Sz H b) :
    (∀ j, Grid.Deep P j ↔ D j) ∧ (∀ l, Grid.Rich P l ↔ H l) := by
  obtain ⟨x,bx⟩ := d.bound
  obtain ⟨y,by'⟩ := h.bound
  constructor
  · refine fun j => ⟨fun t => ?_,fun t n => ⟨n+1,Nat.lt_succ_self _,(s.eq _ _).mpr (.inr (.inl t))⟩⟩
    obtain ⟨l,k,w⟩ := t (y+L)
    rcases (s.eq _ _).mp w with r|r|⟨_,e,_⟩
    · have := by' _ r; omega
    · exact r
    omega
  refine fun l => ⟨fun t => ?_,fun t n => ⟨n+1,Nat.lt_succ_self _,(s.eq _ _).mpr (.inl t)⟩⟩
  obtain ⟨j,k,w⟩ := t (x+J)
  rcases (s.eq _ _).mp w with r|r|⟨_,_,e⟩
  · exact r
  · have := bx _ r; omega
  omega

/-- Restrict the incidence relation to the two total images.
    The first top coordinate controls the left action there, the suffix controls the right. -/
theorem invariance (c : Law P Q A) {i m} (u : Hit A i) (v : EndHit A m) (t : T) :
    A.dom t i ∧ A.ran t m ∧ (P m (A.a t i) ↔ P m i) ∧ (P (A.b t m) i ↔ P m i) := by
  obtain ⟨p,j,d,rfl⟩ := u
  obtain ⟨q,l,r,rfl⟩ := v
  have ld (s : T) : A.dom s (A.a p j) :=
    ((c.ld p (mulT s p) j).mp d).1 |> fun h => ((c.ld s p j).mp h).2
  have rd (s : T) : A.ran s (A.b q l) :=
    ((c.rd (mulT q s) q l).mp r).1 |> fun h => ((c.rd q s l).mp h).2
  have aa (s : T) : A.a s (A.a p j) = A.a (mulT s p) j :=
    (c.left s p j ((c.ld s p j).mpr ⟨d,ld s⟩)).1.symm
  have bb (s : T) : A.b s (A.b q l) = A.b (mulT q s) l :=
    (c.right q s l ((c.rd q s l).mpr ⟨r,rd s⟩)).1.symm
  have link (s : T) : P (A.b q l) (A.a (mulT s p) j) ↔ P (A.b (mulT q s) l) (A.a p j) := by
    rw [← aa,← bb]
    simpa only [ld s,rd s,true_and] using c.link s (A.b q l) (A.a p j)
  rw [aa,bb]
  exact ⟨ld _,rd _,link (mulT t q),(link (mulT p t)).symm⟩

structure Seal (A : Act G) (D H : Nat → Prop) : Prop where
  col : ∀ t j, A.dom t j → D (A.a t j) → D j
  row : ∀ t l, A.ran t l → H (A.b t l) → H l

def plus (X : Nat → Prop) (i j : Nat) := X j ∨ j=i

/-- Only the extra column or row can enter a centre from outside. -/
theorem boundary (s : Shape P D H L J E) (d : Sz D a) (h : Sz H b)
    (c : Law P Q A) (ml : Many A) (mr : ManyR A) :
    (∀ t j, A.dom t j → D (A.a t j) → D j ∨ (E ∧ j=J ∧ EndHit A L ∧ ¬ Hit A J)) ∧
    (∀ t l, A.ran t l → H (A.b t l) → H l ∨ (E ∧ l=L ∧ Hit A J ∧ ¬ EndHit A L)) := by
  obtain ⟨x,bx⟩ := d.bound
  obtain ⟨y,by'⟩ := h.bound
  obtain ⟨i,f,u⟩ := ml (x+J)
  obtain ⟨t,l,e,r⟩ := mr (y+L)
  let m := A.b t l
  have v : EndHit A m := ⟨t,l,r,rfl⟩
  have ne : m ≠ L := by unfold m; omega
  have nh : ¬ H m := fun z => by have := by' _ z; unfold m at *; omega
  have nd : ¬ D i := fun z => by have := bx _ z; omega
  have nj : i≠J := by omega
  have no : ¬ P m i := by simp [s.eq,nh,nd,ne]
  constructor
  · intro w j a k
    obtain ⟨_,p⟩ := (c.link w m j).mp ⟨a,(s.eq _ _).mpr (.inr (.inl k))⟩
    rcases (s.eq _ _).mp p with z|z|⟨g,o,rfl⟩
    · exact (no ((invariance c u v w).2.2.2.mp ((s.eq _ _).mpr (.inl z)))).elim
    · exact .inl z
    refine .inr ⟨g,rfl,⟨w,m,(invariance c u v w).2.1,o⟩,?_⟩
    intro hit
    have z := (invariance c hit v w).2.2.1.mp ((s.eq _ _).mpr (.inr (.inl k)))
    simp [s.eq,nh,s.col,ne] at z
  intro w l a k
  obtain ⟨_,p⟩ := (c.link w l i).mpr ⟨a,(s.eq _ _).mpr (.inl k)⟩
  rcases (s.eq _ _).mp p with z|z|⟨g,rfl,o⟩
  · exact .inl z
  · exact (no ((invariance c u v w).2.2.1.mp ((s.eq _ _).mpr (.inr (.inl z))))).elim
  refine .inr ⟨g,rfl,⟨w,i,(invariance c u v w).1,o⟩,?_⟩
  intro hit
  have z := (invariance c u hit w).2.2.2.mp ((s.eq _ _).mpr (.inl k))
  simp [s.eq,nd,s.row,nj] at z

theorem sealedAxes (s : Shape P D H L J E) (d : Sz D a) (h : Sz H b)
    (c : Law P Q A) (ml : Many A) (mr : ManyR A) (sync : E → (Hit A J ↔ EndHit A L)) :
    Seal A D H := by
  obtain ⟨f,g⟩ := boundary s d h c ml mr
  exact ⟨fun t j a u => (f t j a u).elim id (fun z => (z.2.2.2 ((sync z.1).mpr z.2.2.1)).elim),
    fun t l a u => (g t l a u).elim id (fun z => (z.2.2.2 ((sync z.1).mp z.2.2.1)).elim)⟩

theorem activeAxes (s : Shape P D H L J E) (c : Law P Q A) (e : E)
    (u : Hit A J) (v : EndHit A L) (f : Seal A D H) : Seal A (plus D J) (plus H L) := by
  have val := (invariance c u v)
  have w := (s.eq _ _).mpr (.inr (.inr ⟨e,rfl,rfl⟩))
  have l (t) : A.b t L=L :=
    (((s.eq _ _).mp ((val t).2.2.2.mpr w)).resolve_left (fun h =>
      s.row (f.row t L (val t).2.1 h)) |>.resolve_left s.col).2.1
  have j (t) : A.a t J=J :=
    (((s.eq _ _).mp ((val t).2.2.1.mpr w)).resolve_left s.row |>.resolve_left
      (fun h => s.col (f.col t J (val t).1 h))).2.2
  constructor
  · rintro t i d (a|a)
    · exact .inl (f.col t i d a)
    have z := ((c.link t L i).mp ⟨d,by rw [a]; exact w⟩).2
    rw [l] at z
    exact ((s.eq _ _).mp z).elim (fun h => (s.row h).elim) fun k => k.imp_right And.right |>.imp_right And.right
  rintro t m d (a|a)
  · exact .inl (f.row t m d a)
  have z := ((c.link t m J).mpr ⟨d,by rw [a]; exact w⟩).2
  rw [j] at z
  rcases (s.eq _ _).mp z with h|h|g
  · exact .inl h
  · exact (s.col h).elim
  exact .inr g.2.1
end Cell
