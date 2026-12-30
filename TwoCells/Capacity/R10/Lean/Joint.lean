import FieldInstance
import R10Core
open Finset Function
namespace Joint
noncomputable section
variable {W R : Type} [DecidableEq R]

noncomputable def Answers (w : Finset W) (use : W → Finset R) (ban : Finset R) :=
  ∃ x ∈ w, Disjoint (use x) ban

noncomputable def Represents (w t : Finset W) (use : W → Finset R) :=
  t ⊆ w ∧ ∀ ban, Answers w use ban → Answers t use ban

noncomputable def minima (s : Finset (Finset R)) :=
  s.filter fun x => ∀ y ∈ s, y ⊆ x → x ⊆ y

theorem below {s : Finset (Finset R)} {x} (h : x ∈ s) :
    ∃ y ∈ minima s, y ⊆ x := by
  let t := s.filter (fun y => y ⊆ x)
  have a : x ∈ t := mem_filter.mpr ⟨h,Subset.rfl⟩
  obtain ⟨y,v,b⟩ := Finset.exists_min_image t Finset.card ⟨x,a⟩
  obtain ⟨g,u⟩ := mem_filter.mp v
  refine ⟨y,mem_filter.mpr ⟨g,?_⟩,u⟩
  intro z m l
  have e := Finset.eq_of_subset_of_card_le l (b z (mem_filter.mpr ⟨m,l.trans u⟩))
  exact e ▸ Subset.rfl

theorem transfer {w t : Finset W} {use : W → Finset R} :
    Represents w t use ↔ t ⊆ w ∧ minima (w.image use) ⊆ t.image use := by
  constructor
  · rintro ⟨sub,valid⟩
    refine ⟨sub,?_⟩
    intro r u
    obtain ⟨v,a⟩ := mem_filter.mp u
    obtain ⟨i,hi,rfl⟩ := mem_image.mp v
    let b := w.biUnion use \ use i
    obtain ⟨j,hj,d⟩ := valid b ⟨i,hi,disjoint_left.mpr (fun _ x z => (mem_sdiff.mp z).2 x)⟩
    have p : use j ⊆ use i := by
      intro k h
      by_contra n
      exact disjoint_left.mp d h (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_,sub hj,h⟩,n⟩)
    exact mem_image.mpr ⟨j,hj,Subset.antisymm p (a _ (mem_image.mpr ⟨_,sub hj,rfl⟩) p)⟩
  rintro ⟨sub,h⟩
  refine ⟨sub,?_⟩
  rintro b ⟨i,g,d⟩
  obtain ⟨m,t,u⟩ := below (mem_image.mpr ⟨i,g,rfl⟩ : use i ∈ w.image use)
  obtain ⟨j,v,rfl⟩ := mem_image.mp (h t)
  exact ⟨j,v,d.mono_left u⟩

theorem shortest [DecidableEq W] (w : Finset W) (use : W → Finset R) :
    (∃ t, Represents w t use ∧ t.card = (minima (w.image use)).card) ∧
    ∀ t, Represents w t use → (minima (w.image use)).card ≤ t.card := by
  have lo (t) (h : Represents w t use) :=
    (card_le_card (transfer.mp h).2).trans card_image_le
  refine ⟨?_,lo⟩
  let s := minima (w.image use)
  have f (x : ↥s) : ∃ i ∈ w, use i=x.val :=
    mem_image.mp (mem_filter.mp x.property).1
  choose g a b using f
  let t := s.attach.image g
  have v : Represents w t use := by
    apply transfer.mpr
    constructor
    · intro i h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact a x
    intro x h
    exact mem_image.mpr ⟨g ⟨x,h⟩,mem_image.mpr ⟨⟨x,h⟩,mem_attach _ _,rfl⟩,b _⟩
  exact ⟨t,v,le_antisymm (card_image_le.trans (le_of_eq card_attach)) (lo t v)⟩

theorem join {w t u v : Finset W} {use : W → Finset R}
    (h : Represents w t use) (k : Represents u v use) (ban : Finset R) :
    (∃ x ∈ w, ∃ y ∈ u, Disjoint (use x) (use y) ∧ Disjoint (use x ∪ use y) ban) ↔
    (∃ x ∈ t, ∃ y ∈ v, Disjoint (use x) (use y) ∧ Disjoint (use x ∪ use y) ban) := by
  constructor
  · rintro ⟨x,a,y,b,i,j⟩
    obtain ⟨l,r⟩ := disjoint_union_left.mp j
    obtain ⟨x',u',s⟩ := h.2 (use y ∪ ban) ⟨x,a,disjoint_union_right.mpr ⟨i,l⟩⟩
    obtain ⟨i',l'⟩ := disjoint_union_right.mp s
    obtain ⟨y',v',p⟩ := k.2 (use x' ∪ ban) ⟨y,b,disjoint_union_right.mpr ⟨i'.symm,r⟩⟩
    obtain ⟨j',r'⟩ := disjoint_union_right.mp p
    exact ⟨x',u',y',v',j'.symm,disjoint_union_left.mpr ⟨l',r'⟩⟩
  rintro ⟨x,a,y,b,i,j⟩
  exact ⟨x,h.1 a,y,k.1 b,i,j⟩

omit [DecidableEq R] in
theorem charge {I J : Type} [Fintype I] [Fintype J] (E : Finset R)
    (own : J → I → R) (inj : ∀ j, Injective (own j))
    (hit : ∀ i, ∃ j, own j i ∈ E) : Fintype.card I ≤ Fintype.card J * E.card := by
  choose c h using hit
  let pay : I → J × ↥E := fun i => (c i,⟨own (c i) i,h i⟩)
  have p : Injective pay := by
    intro i j e
    have a : c i = c j := congrArg Prod.fst e
    have b : own (c i) i = own (c j) j := congrArg (fun x => x.2.val) e
    rw [a] at b
    exact inj _ b
  simpa using Fintype.card_le_of_injective pay p

omit [DecidableEq R] in
theorem three {I : Type} [Fintype I] (E : Finset R) (x y z : I → R)
    (a : Injective x) (b : Injective y) (c : Injective z)
    (hit : ∀ i, x i ∈ E ∨ y i ∈ E ∨ z i ∈ E) : Fintype.card I ≤ 3*E.card := by
  let o : Fin 3 → I → R := fun j => if j=0 then x else if j=1 then y else z
  have v (j) : Injective (o j) := by unfold o; split; exact a; split; exact b; exact c
  have h (i) : ∃ j, o j i ∈ E := by
    rcases hit i with t|t|t
    · exact ⟨0,t⟩
    · exact ⟨1,t⟩
    · exact ⟨2,t⟩
  simpa using charge E o v h
end
end Joint
