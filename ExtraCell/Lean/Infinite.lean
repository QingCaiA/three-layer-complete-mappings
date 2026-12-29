import InfiniteTags

namespace Lift
open Layers S
open scoped Classical
noncomputable section
variable {G : Type} [Grp G] {P : Nat → Nat → Prop}
  {a : Nat → Nat} {b : Nat → Nat → Nat} {q : Nat → Nat → G} {d : Nat → Nat → Nat → G}

abbrev Triple (G : Type) := Nat × G × Nat

def asMid (z : Triple G) := mid z.1 z.2.1 z.2.2

def extend (u : Triple G → Triple G) : S G → S G
  | top i m n => top i m n
  | bot i m n => bot i m n
  | mid i g l => asMid (u (i,g,l))

omit [Grp G] in
theorem extendBij {u : Triple G → Triple G} (h : Function.Bijective u) :
    Function.Bijective (extend u) := by
  have inj : Function.Injective (asMid (G := G)) := by
    rintro ⟨i,x,l⟩ ⟨j,y,m⟩ e
    simpa [asMid] using e
  constructor
  · intro x y e
    cases x <;> cases y <;> simp only [extend, inj.eq_iff, h.1.eq_iff] at e <;>
      first | exact e | cases e; rfl | cases e
  · intro y
    cases y with
    | top i m n => exact ⟨top i m n,rfl⟩
    | bot i m n => exact ⟨bot i m n,rfl⟩
    | mid i g m =>
      obtain ⟨⟨j,x,l⟩,u'⟩ := h.2 (i,g,m)
      exact ⟨mid j x l,congrArg asMid u'⟩

theorem unlimited (h : Grid.Support P) (cnt : Denumerable G) :
    ∃ f : S G → S G, Function.Bijective f ∧
      Function.Bijective (fun x => op P a b q d x (f x)) ∧
      (∀ i m n, f (top i m n) = top i m n) ∧ (∀ i m n, f (bot i m n) = bot i m n) := by
  obtain ⟨E,v,left⟩ := infiniteTriple q h cnt
  have edge (i : Nat) (x : G) (l : Nat) : ∃ p : (G × Nat) × (Nat × G),
      E i p.1.1 p.1.2 p.2.1 p.2.2 l x := by
    obtain ⟨g,m,j,y,e⟩ := left i x l
    exact ⟨((g,m),(j,y)),e⟩
  let r := fun i x l => (edge i x l).choose
  have e (i x l) : E i (r i x l).1.1 (r i x l).1.2 (r i x l).2.1 (r i x l).2.2 l x :=
    (edge i x l).choose_spec
  have unique (i g m j y l x) (z : E i g m j y l x) :
      r i x l = ((g,m),(j,y)) := by
    obtain ⟨a',b'⟩ := v.lab (e i x l) z
    have w := e i x l
    rw [a',b'] at w
    have t := v.row w z
    exact Prod.ext (Prod.ext a' b') (Prod.ext t.1 t.2.1)
  let R := fun z : Triple G =>
    let p := r z.1 z.2.1 z.2.2
    (p.2.1,p.2.2,p.1.2)
  let U := fun z : Triple G => (z.1,(r z.1 z.2.1 z.2.2).1)
  have br : Function.Bijective R := by
    constructor
    · rintro ⟨i,x,l⟩ ⟨a',w,k⟩ eq
      simp only [R,Prod.mk.injEq] at eq
      have z := e i x l
      rw [eq.1,eq.2.1,eq.2.2] at z
      obtain ⟨ia,gg⟩ := v.col z (e a' w k)
      rw [gg,ia] at z
      have t := v.row z (e a' w k)
      exact Prod.ext ia (Prod.ext t.2.2.2 t.2.2.1)
    · rintro ⟨j,y,m⟩
      obtain ⟨i,g,l,x,z⟩ := v.allCol j y m
      exact ⟨(i,x,l),by simp only [R,unique _ _ _ _ _ _ _ z]⟩
  have bu : Function.Bijective U := by
    constructor
    · rintro ⟨i,x,l⟩ ⟨a',w,k⟩ eq
      simp only [U,Prod.mk.injEq] at eq
      obtain ⟨rfl,t⟩ := eq
      have z := e i x l
      rw [t] at z
      have p := v.row z (e i w k)
      exact Prod.ext rfl (Prod.ext p.2.2.2 p.2.2.1)
    · rintro ⟨i,g,m⟩
      obtain ⟨j,y,l,x,z⟩ := v.allRow i g m
      exact ⟨(i,x,l),by simp only [U,unique _ _ _ _ _ _ _ z]⟩
  refine ⟨extend R,extendBij br,?_,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  have eq : (fun x => op P a b q d x (extend R x)) = extend U := by
    funext x
    cases x with
    | top _ _ _ => rfl
    | bot _ _ _ => rfl
    | mid i y l =>
      have z := v.ok (e i y l)
      simp only [extend,asMid,U,R,op,z.1,ite_true,z.2]
  rw [eq]
  exact extendBij bu

end
end Lift
