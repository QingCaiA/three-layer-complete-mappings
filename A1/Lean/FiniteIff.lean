import FiniteCase

/-!
Classification of all the connecting maps parametrized in FiniteCase.
Two distinct image values always suffice.  For a singleton image the
obstruction also holds at 0, because all top right inputs are occupied.
-/

namespace Small
open Layers S M

def Four (a b c d : Fin 4) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

instance (a b c d : Fin 4) : Decidable (Four a b c d) := by
  unfold Four
  infer_instance

theorem fill : ∀ a b : Fin 4, a ≠ b → ∃ c d, Four a b c d := by
  decide +kernel

theorem cover : ∀ a b c d : Fin 4, Four a b c d →
    ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d := by
  decide +kernel

theorem complement : ∀ a : Fin 4, ∃ b c d, Four a b c d := by
  decide +kernel

theorem fourSurj (g : Fin 4 → Fin 4) (h : Function.Injective g) :
    Function.Surjective g := by
  have distinct : Four (g 0) (g 1) (g 2) (g 3) := by
    unfold Four
    repeat' first | constructor | exact fun e => absurd (h e) (by decide +kernel)
  intro i
  rcases cover _ _ _ _ distinct i with rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

theorem topSupply {σ : Fin 4 → Fin 4} {f : S → S}
    (h : Function.Surjective (fun x => op σ x (f x))) (n : Nat) (i : Fin 4) :
    ∃ j : Fin 4, ∃ m, f (top (i,m)) = top (j,n) := by
  obtain ⟨x,hx⟩ := h (top (i,n))
  change op σ x (f x) = _ at hx
  generalize hy : f x = y at hx
  rcases x with ⟨k,m⟩|u|r <;> rcases y with ⟨j,t⟩|v|s <;> simp [op,upperOp] at hx
  rw [hx.1,hx.2] at hy
  exact ⟨j,m,hy⟩

theorem topOccupied {σ : Fin 4 → Fin 4} {f : S → S}
    (hf : Function.Injective f) (h : Function.Surjective (fun x => op σ x (f x)))
    (u : M) (p : T) : f (mid u) ≠ top p := by
  rcases p with ⟨j,n⟩
  let g := fun i => Classical.choose (topSupply h n i)
  have eg (i) : ∃ m, f (top (i,m)) = top (g i,n) := Classical.choose_spec (topSupply h n i)
  have hg : Function.Injective g := by
    intro i k e
    obtain ⟨m,hm⟩ := eg i
    obtain ⟨r,hr⟩ := eg k
    rw [e] at hm
    exact congrArg Prod.fst (top.inj (hf (hm.trans hr.symm)))
  obtain ⟨i,hi⟩ := fourSurj g hg j
  obtain ⟨m,hm⟩ := eg i
  rw [hi] at hm
  intro eq
  have := hf (eq.trans hm.symm)
  contradiction

theorem forceOutside {σ : Fin 4 → Fin 4} {f : S → S}
    (hf : Function.Injective f) (h : Function.Surjective (fun x => op σ x (f x)))
    (i : Fin 4) (hi : ∀ j, σ j ≠ i) (a : Bool) (x : S)
    (hx : op σ x (f x) = mid (cell i a)) :
    x = mid (cell i false) ∨
      (x = mid (cell i true) ∧ ∃ b, f x = mid (cell 0 b)) := by
  have co : ∀ u p, x = mid u → f x ≠ top p := by
    rintro u p rfl
    exact topOccupied hf h u p
  generalize f x = y at co hx ⊢
  rcases x with p|(_|⟨j,_|_⟩)|n <;> rcases y with q|(_|⟨k,b⟩)|m <;>
    first | exact False.elim (co _ _ rfl rfl) | simp [op,rees,down,hi] at hx
  · exact .inl (by rw [hx.1])
  · by_cases hz : k = 0
    · simp [hz] at hx
      exact .inr ⟨by rw [hx.1],b,by rw [hz]⟩
    · simp [hz] at hx

theorem outside {σ : Fin 4 → Fin 4} {f : S → S}
    (hf : Function.Injective f) (h : Function.Surjective (fun x => op σ x (f x)))
    (i : Fin 4) (hi : ∀ j, σ j ≠ i) :
    ∃ b, f (mid (cell i true)) = mid (cell 0 b) := by
  obtain ⟨x,hx⟩ := h (mid (cell i false))
  obtain ⟨y,hy⟩ := h (mid (cell i true))
  rcases forceOutside hf h i hi false x hx with rfl|⟨rfl,u⟩
  · rcases forceOutside hf h i hi true y hy with rfl|⟨rfl,v⟩
    · exact False.elim (Bool.false_ne_true ((cell.inj (mid.inj (hx.symm.trans hy))).2))
    · exact v
  · exact u

theorem twoNecessary (σ : Fin 4 → Fin 4) (cm : HasCM (op σ)) :
    ∃ a b, σ a ≠ σ b := by
  obtain ⟨f,hf,h⟩ := cm
  apply Classical.byContradiction
  intro no
  have same (j) : σ j = σ 0 := Classical.byContradiction fun e => no ⟨j,0,e⟩
  obtain ⟨i,j,k,h0i,h0j,h0k,hij,hik,hjk⟩ := complement (σ 0)
  obtain ⟨a,ha⟩ := outside hf.1 h.2 i (fun t => (same t).symm ▸ h0i)
  obtain ⟨b,hb⟩ := outside hf.1 h.2 j (fun t => (same t).symm ▸ h0j)
  obtain ⟨c,hc⟩ := outside hf.1 h.2 k (fun t => (same t).symm ▸ h0k)
  have : a = b ∨ a = c ∨ b = c := by cases a <;> cases b <;> cases c <;> simp
  rcases this with rfl|rfl|rfl
  · exact hij (cell.inj (mid.inj (hf.1 (ha.trans hb.symm)))).1
  · exact hik (cell.inj (mid.inj (hf.1 (ha.trans hc.symm)))).1
  · exact hjk (cell.inj (mid.inj (hf.1 (hb.trans hc.symm)))).1

/-!
The two top rows a,b supply A,B respectively.  Among the two remaining
rows C,D, flip the last coordinate of C only. This puts the two scarce
true-labelled inputs in different output columns.
-/

def route (a b A B C : Fin 4) : S → S
  | top (i,n) =>
    if i = a ∨ i = b then
      match n with
      | 0 => mid (cell (if i = a then A else B) false)
      | 1 => mid (cell (if i = a then A else B) true)
      | m+2 => top (i,m)
    else top (i,n)
  | mid zero => mid zero
  | mid (cell i x) =>
    if i = A then bot x.toNat else
    if i = B then bot (x.toNat + 2) else
    mid (cell i (if i = C then !x else x))
  | bot n => bot (n+4)

def unroute (a b A B C : Fin 4) : S → S
  | top (i,n) => top (i,if i = a ∨ i = b then n+2 else n)
  | mid zero => mid zero
  | mid (cell i x) =>
    if i = A then top (a,x.toNat) else
    if i = B then top (b,x.toNat) else
    mid (cell i (if i = C then !x else x))
  | bot 0 => mid (cell A false)
  | bot 1 => mid (cell A true)
  | bot 2 => mid (cell B false)
  | bot 3 => mid (cell B true)
  | bot (n+4) => bot n

theorem unrouteRoute {a b A B : Fin 4} (C : Fin 4) (h : a ≠ b) (e : A ≠ B)
    (x : S) : unroute a b A B C (route a b A B C x) = x := by
  rcases x with ⟨i,n⟩|(_|⟨i,t⟩)|n
  · by_cases ha : i = a
    · subst i
      match n with
      | 0 | 1 | _+2 => simp [route,unroute]
    by_cases hb : i = b
    · subst i
      match n with
      | 0 | 1 | _+2 => simp [route,unroute,Ne.symm h,Ne.symm e]
    simp [route,unroute,ha,hb]
  · rfl
  · by_cases hA : i = A
    · subst i
      cases t <;> simp [route,unroute]
    by_cases hB : i = B
    · subst i
      cases t <;> simp [route,unroute,Ne.symm e]
    by_cases hC : i = C
    · subst C
      simp [route,unroute,hA,hB]
    simp [route,unroute,hA,hB,hC]
  · rfl

theorem routeUnroute {a b A B : Fin 4} (C : Fin 4) (h : a ≠ b) (e : A ≠ B)
    (x : S) : route a b A B C (unroute a b A B C x) = x := by
  rcases x with ⟨i,n⟩|(_|⟨i,t⟩)|n
  · by_cases w : i = a ∨ i = b <;> simp [route,unroute,w]
  · rfl
  · by_cases hA : i = A
    · subst i
      cases t <;> simp [route,unroute]
    by_cases hB : i = B
    · subst i
      cases t <;> simp [route,unroute,Ne.symm e,Ne.symm h]
    by_cases hC : i = C
    · subst C
      simp [route,unroute,hA,hB]
    simp [route,unroute,hA,hB,hC]
  · match n with
    | 0 | 1 | 2 | 3 | _+4 => simp [route,unroute,Ne.symm e]

theorem fromInverse {f : S → S} (r : S → S) (hr : ∀ x, r (f x) = x)
    (hf : ∀ x, f (r x) = x) : Function.Bijective f := by
  refine ⟨?_,fun x => ⟨r x,hf x⟩⟩
  intro x y eq
  exact (hr x).symm.trans ((congrArg r eq).trans (hr y))

theorem routeBij {a b A B : Fin 4} (C : Fin 4) (h : a ≠ b) (e : A ≠ B) :
    Function.Bijective (route a b A B C) :=
  fromInverse (unroute a b A B C) (unrouteRoute C h e) (routeUnroute C h e)

def column (A B C : Fin 4) : S → S
  | mid (cell i t) =>
    mid (cell (if i = A then 2 else if i = B then 3 else
                if i = C then (if t then 1 else 0) else (if t then 0 else 1)) t)
  | x => x

def uncolumn (A B C D : Fin 4) : S → S
  | mid (cell j t) =>
    mid (cell (if j = 2 then A else if j = 3 then B else
                if j = 0 then (if t then D else C) else (if t then C else D)) t)
  | x => x

theorem columnBij {A B C D : Fin 4} (h : Four A B C D) :
    Function.Bijective (column A B C) := by
  refine fromInverse (uncolumn A B C D) ?_ ?_
  · rintro (p|(_|⟨i,t⟩)|n) <;> try rfl
    have w := cover _ _ _ _ h i
    obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h
    rcases w with rfl|rfl|rfl|rfl <;> cases t <;>
      simp [column,uncolumn,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]
  · rintro (p|(_|⟨i,t⟩)|n) <;> try rfl
    have w := cover 0 1 2 3 (by decide +kernel) i
    obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h
    rcases w with rfl|rfl|rfl|rfl <;> cases t <;>
      simp [column,uncolumn,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]

theorem routeProduct (σ : Fin 4 → Fin 4) {a b : Fin 4} (C : Fin 4)
    (h : σ a ≠ σ b) (x : S) :
    op σ x (column (σ a) (σ b) C (route a b (σ a) (σ b) C x)) =
    route a b (σ a) (σ b) C x := by
  rcases x with ⟨i,n⟩|(_|⟨i,t⟩)|n
  · by_cases ha : i = a
    · subst i
      match n with
      | 0 | 1 | _+2 => simp [route,column,op,down,rees,upperOp]
    by_cases hb : i = b
    · subst i
      match n with
      | 0 | 1 | _+2 => simp [route,column,op,down,rees,upperOp,ha,Ne.symm h]
    simp [route,column,op,upperOp,ha,hb]
  · rfl
  · by_cases hA : i = σ a
    · subst i
      simp [route,column,op,lowerOp]
    by_cases hB : i = σ b
    · subst i
      simp [route,column,op,lowerOp,Ne.symm h]
    by_cases hC : i = C
    · subst C
      cases t <;> simp [route,column,op,rees,hA,hB]
    cases t <;> simp [route,column,op,rees,hA,hB,hC]
  · rfl

theorem twoSufficient (σ : Fin 4 → Fin 4) (h : ∃ a b, σ a ≠ σ b) :
    HasCM (op σ) := by
  obtain ⟨a,b,hab⟩ := h
  obtain ⟨C,D,hF⟩ := fill _ _ hab
  have hr := routeBij C (fun e => hab (congrArg σ e)) hab
  have hc := columnBij hF
  refine ⟨fun x => column (σ a) (σ b) C (route a b (σ a) (σ b) C x),?_,?_⟩
  · refine ⟨fun {_ _} e => hr.1 (hc.1 e),?_⟩
    intro y
    obtain ⟨z,rfl⟩ := hc.2 y
    obtain ⟨x,rfl⟩ := hr.2 z
    exact ⟨x,rfl⟩
  · rw [funext (routeProduct σ C hab)]
    exact hr

theorem finiteIff (σ : Fin 4 → Fin 4) :
    HasCM (op σ) ↔ ∃ a b, σ a ≠ σ b :=
  ⟨twoNecessary σ,twoSufficient σ⟩

end Small
