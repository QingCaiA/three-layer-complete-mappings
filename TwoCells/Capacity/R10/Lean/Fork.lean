import Repair
open Function Finset SumFive
namespace Repair
noncomputable section
abbrev Triple := ℕ × ℕ × ℕ
inductive Fork where
  | done
  | ask (j : ℕ) (next : Triple → Fork)

noncomputable def ok (x y : Triple) :=
  x == y || ((x.1 != y.1) && (x.2.1 != y.2.1) && (x.2.2 != y.2.2))
noncomputable def supports (seen : List Triple) (target : ℕ → Triple) :=
  (List.range 56).all fun i => seen.contains (target i)

noncomputable def check (menu : ℕ → List Triple) (a b : ℕ → Triple) : Fork → List Triple → Bool :=
  Fork.rec (motive := fun _ => List Triple → Bool)
    (fun seen => supports seen a || supports seen b)
    (fun j _ ih seen => (menu j).all fun r =>
      if seen.all (ok r) then ih r (r::seen) else true)

theorem checkSound (menu : ℕ → List Triple) (a b : ℕ → Triple)
    (S : Triple → Prop) (provide : ∀ j, ∃ r ∈ menu j, S r)
    (separate : ∀ r t, S r → S t → ok r t = true)
    (tree : Fork) (seen : List Triple)
    (good : ∀ t ∈ seen, S t) (pass : check menu a b tree seen = true) :
    (∀ i : Fin 56, S (a i)) ∨ (∀ i : Fin 56, S (b i)) := by
  induction tree generalizing seen with
  | done =>
    have go (z) (p : supports seen z=true) (i : Fin 56) : S (z i) := by
      have w := List.all_eq_true.mp p i.val (List.mem_range.mpr i.isLt)
      exact good _ (List.contains_iff_mem.mp w)
    change (supports seen a || supports seen b) = true at pass
    rw [Bool.or_eq_true] at pass
    exact pass.imp (go a) (go b)
  | ask j k ih =>
    obtain ⟨r,h,e⟩ := provide j
    have w : seen.all (ok r)=true := List.all_eq_true.mpr (fun t y => separate _ _ e (good _ y))
    change ((menu j).all fun r =>
      if seen.all (ok r) then check menu a b (k r) (r::seen) else true) = true at pass
    have f := List.all_eq_true.mp pass _ h
    rw [if_pos w] at f
    apply ih r (r::seen) _ f
    intro t u
    rcases List.mem_cons.mp u with rfl|g
    · exact e
    exact good _ g

noncomputable def code (x : M) := num (en x)
theorem code_inj : Injective code := by
  intro x y g
  have h (x : M) : mat (vec (code x)) = x := by rw [code,(digits _).2,undo]
  rw [← h x,← h y,g]

noncomputable def triple (F : M → M) (x : M) : Triple := (code x,code (F x),code (x*F x))
noncomputable def real (F : M → M) (t : Triple) := ∃ x, triple F x=t

theorem separate {F : M → M} (a : Injective F) (b : Injective (fun x => x*F x))
    (r t) (u : real F r) (v : real F t) : ok r t = true := by
  obtain ⟨i,rfl⟩ := u
  obtain ⟨j,rfl⟩ := v
  by_cases h : i=j
  · simp [h,ok]
  have p : code i ≠ code j := fun e => h (code_inj e)
  have q : code (F i) ≠ code (F j) := fun e => h (a (code_inj e))
  have r : code (i * F i) ≠ code (j * F j) := fun e => h (b (code_inj e))
  simp [ok,triple,p,q,r]

theorem validRow {F G : M → M} {x y} (a : Injective F) (g : F y=G x)
    (k : ∀ i, i ∉ inside → F i=G i) (h : y ∈ inside) : x ∈ inside := by
  by_contra n
  have e : y=x := a (g.trans (k x n).symm)
  exact n (e ▸ h)
end
end Repair
