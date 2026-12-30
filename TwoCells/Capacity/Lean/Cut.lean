import Model

/- A finite ideal forces a complete mapping to preserve membership on
   both selected columns. -/
namespace Cut
open Layers Lift
open scoped Classical
noncomputable section

variable {X : Type} {op : X → X → X} {I : X → Prop}

structure Ideal (op : X → X → X) (I : X → Prop) : Prop where
  left : ∀ x y, I x → I (op x y)
  right : ∀ x y, I y → I (op x y)

def inside (h : Ideal op I) (x y : Subtype I) : Subtype I :=
  ⟨op x.val y.val,h.left _ _ x.property⟩

def Piece (op : X → X → X) (A : X → Prop) : Prop :=
  ∃ f : Subtype A → Subtype A, Function.Bijective f ∧
    ∃ g : Subtype A → Subtype A, Function.Bijective g ∧
      ∀ x, op x.val (f x).val = (g x).val

abbrev Outside (op : X → X → X) (I : X → Prop) : Prop := Piece op (fun x => ¬ I x)

def Small (A : X → Prop) : Prop :=
  ∃ l : List X, l.Nodup ∧ ∀ x, x ∈ l ↔ A x

theorem smallOfNumbered (I : X → Prop) [Numbered (Subtype I)] : Small I := by
  let d := fun t : Fin (Numbered.size (Subtype I)) =>
    (Numbered.bij (G := Subtype I) |>.2 t).choose
  have de (t) : Numbered.index (d t) = t := (Numbered.bij (G := Subtype I) |>.2 t).choose_spec
  let f := fun t => (d t).val
  have inj : Function.Injective f := by
    intro i j z
    exact (de i).symm.trans ((congrArg Numbered.index (show d i = d j from Subtype.ext z)).trans (de j))
  refine ⟨(List.finRange _).map f,
    List.Pairwise.map f (fun _ _ ne eq => ne (inj eq)) (List.nodup_finRange _),?_⟩
  intro x
  constructor
  · intro e
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
    exact (d i).property
  · intro h
    let u : Subtype I := ⟨x,h⟩
    exact List.mem_map.mpr ⟨Numbered.index u,List.mem_finRange _,
      congrArg Subtype.val (show d (Numbered.index u) = u from Numbered.bij.1 (de _))⟩

theorem smallSubset {J : X → Prop} (s : Small I) (h : ∀ x, J x → I x) : Small J := by
  obtain ⟨l,n,e⟩ := s
  refine ⟨l.filter (fun x => decide (J x)),List.Pairwise.filter _ n,?_⟩
  intro x
  simp only [List.mem_filter, decide_eq_true_eq, e]
  exact ⟨fun a => a.2, fun b => ⟨h x b,b⟩⟩

theorem saturate (s : Small I) {f : X → X} (u : Function.Injective f)
    (h : ∀ x, I x → I (f x)) : ∀ x, I (f x) ↔ I x := by
  obtain ⟨l,n,e⟩ := s
  have nd : (l.map f).Nodup := List.Pairwise.map f (fun _ _ ne eq => ne (u eq)) n
  have within : l.map f ⊆ l := by
    intro y m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact (e _).mpr (h x ((e _).mp hx))
  intro x
  refine ⟨fun hx => ?_,h x⟩
  by_cases w : f x ∈ l.map f
  · obtain ⟨y,hy,z⟩ := List.mem_map.mp w
    exact u z ▸ (e y).mp hy
  have nd' := List.nodup_cons.mpr ⟨w,nd⟩
  have inc : f x :: l.map f ⊆ l := by
    intro y m
    rcases List.mem_cons.mp m with rfl|t
    · exact (e _).mpr hx
    · exact within t
  have bad := nd'.length_le_of_subset inc
  rw [List.length_cons,List.length_map] at bad
  exact (Nat.not_succ_le_self _ bad).elim

theorem conserve (h : Ideal op I) (s : Small I) {f : X → X}
    (hf : Function.Bijective f) (hg : Function.Injective (fun x => op x (f x))) :
    (∀ x, I (f x) ↔ I x) ∧ (∀ x, I (op x (f x)) ↔ I x) := by
  have out := saturate s hg (fun x => h.left x (f x))
  let r := fun x => (hf.2 x).choose
  have inv (x) : f (r x) = x := (hf.2 x).choose_spec
  have inj : Function.Injective r :=
    fun {x y} z => (inv x).symm.trans ((congrArg f z).trans (inv y))
  have rev := saturate s inj (fun x hx =>
    (out (r x)).mp (h.right _ _ ((inv x).symm ▸ hx)))
  refine ⟨fun x => ?_,out⟩
  have e : r (f x) = x := hf.1 (inv _)
  exact (rev (f x)).symm.trans (by rw [e])

theorem restrictPerm {f : X → X} (hf : Function.Bijective f)
    (p : ∀ x, I (f x) ↔ I x) :
    Function.Bijective (fun x : Subtype I => (⟨f x.val,(p _).mpr x.property⟩ : Subtype I)) := by
  refine ⟨fun {_ _} e => Subtype.ext (hf.1 (congrArg Subtype.val e)),?_⟩
  intro y
  obtain ⟨x,e⟩ := hf.2 y.val
  exact ⟨⟨x,(p x).mp (e.symm ▸ y.property)⟩,Subtype.ext e⟩

theorem pieceOf {f : X → X} (hf : Function.Bijective f)
    (hg : Function.Bijective (fun x => op x (f x)))
    (p : ∀ x, I (f x) ↔ I x) (q : ∀ x, I (op x (f x)) ↔ I x) : Piece op I :=
  ⟨_,restrictPerm hf p,_,restrictPerm hg q,fun _ => rfl⟩

theorem outsideOf {f : X → X} (hf : Function.Bijective f)
    (hg : Function.Bijective (fun x => op x (f x)))
    (p : ∀ x, I (f x) ↔ I x) (q : ∀ x, I (op x (f x)) ↔ I x) : Outside op I :=
  pieceOf hf hg (fun x => not_congr (p x)) (fun x => not_congr (q x))

theorem insideIff (h : Ideal op I) : HasCM (inside h) ↔ Piece op I := by
  constructor
  · rintro ⟨f,hf,hg⟩
    exact ⟨f,hf,_,hg,fun _ => rfl⟩
  · rintro ⟨f,hf,g,hg,e⟩
    have eq : (fun x => inside h x (f x)) = g := funext fun x => Subtype.ext (e x)
    exact ⟨f,hf,eq.symm ▸ hg⟩

def splice (I : X → Prop) (f : Subtype I → Subtype I)
    (g : {x // ¬ I x} → {x // ¬ I x}) (x : X) : X :=
  if h : I x then (f ⟨x,h⟩).val else (g ⟨x,h⟩).val

theorem spliceBij {f : Subtype I → Subtype I} {g : {x // ¬ I x} → {x // ¬ I x}}
    (hf : Function.Bijective f) (hg : Function.Bijective g) :
    Function.Bijective (splice I f g) := by
  constructor
  · intro x y e
    unfold splice at e
    split at e <;> split at e
    · exact congrArg Subtype.val (hf.1 (Subtype.ext e))
    · rename_i hx hy
      exact ((g ⟨y,hy⟩).property (e ▸ (f ⟨x,hx⟩).property)).elim
    · rename_i hx hy
      exact ((g ⟨x,hx⟩).property (e.symm ▸ (f ⟨y,hy⟩).property)).elim
    · exact congrArg Subtype.val (hg.1 (Subtype.ext e))
  · intro y
    by_cases h : I y
    · obtain ⟨x,e⟩ := hf.2 ⟨y,h⟩
      exact ⟨x.val,(dite_eq_left x.property).trans (congrArg Subtype.val e)⟩
    · obtain ⟨x,e⟩ := hg.2 ⟨y,h⟩
      exact ⟨x.val,(dite_eq_right x.property).trans (congrArg Subtype.val e)⟩

theorem extend (h : Ideal op I) {f : Subtype I → Subtype I}
    (hf : Function.Bijective f) (hg : Function.Bijective (fun x => inside h x (f x)))
    (u : Outside op I) :
    ∃ F : X → X, Function.Bijective F ∧ Function.Bijective (fun x => op x (F x)) ∧
      ∀ x : Subtype I, F x.val = (f x).val := by
  obtain ⟨r,hr,s,hs,e⟩ := u
  refine ⟨splice I f r,spliceBij hf hr,?_,fun x => dite_eq_left x.property⟩
  have eq : (fun x => op x (splice I f r x)) = splice I (fun x => inside h x (f x)) s := by
    funext x
    unfold splice
    by_cases t : I x
    · rw [dite_eq_left t,dite_eq_left t]
      rfl
    · rw [dite_eq_right t,dite_eq_right t]
      exact e ⟨x,t⟩
  rw [eq]
  exact spliceBij hg hs

theorem splitSmall (h : Ideal op I) (s : Small I) :
    HasCM op ↔ HasCM (inside h) ∧ Outside op I := by
  constructor
  · rintro ⟨f,hf,hg⟩
    obtain ⟨p,q⟩ := conserve h s hf hg.1
    exact ⟨(insideIff h).mpr (pieceOf hf hg p q),outsideOf hf hg p q⟩
  · rintro ⟨⟨f,hf,hg⟩,u⟩
    obtain ⟨F,bi,bo,_⟩ := extend h hf hg u
    exact ⟨F,bi,bo⟩

theorem splitIff (h : Ideal op I) [Numbered (Subtype I)] :
    HasCM op ↔ HasCM (inside h) ∧ Outside op I :=
  splitSmall h (smallOfNumbered I)

end
end Cut
