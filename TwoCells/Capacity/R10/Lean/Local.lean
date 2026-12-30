import Certificate
open Function Finset SumFive
namespace Repair
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

theorem altOutside (x : M) (hx : x ∉ inside) : alt x=f x := by
  have h : test (fun i =>
    let x := vec i
    let j := rd nameA (num x)
    (altT x == ft x) || (decide (j<56) && (row j == x))) = true := by decide +kernel
  have v := spec h (digits (en x)).1
  rw [(digits (en x)).2] at v
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at v
  rcases v with l|⟨u,e⟩
  · exact congrArg mat l
  apply False.elim; apply hx
  exact mem_image.mpr ⟨⟨_,u⟩,mem_univ _,(congrArg mat e).trans (undo x)⟩

theorem altWorks : Bijective alt ∧ Bijective (fun x => x * alt x) := by
  refine ⟨invert alt altT altInv (fun _ => rfl) (by decide +kernel),?_⟩
  exact invert _ (fun x => mulT x (altT x)) altP (fun X => prod_eq X (alt X)) (by decide +kernel)

theorem altNe : alt ≠ f := by
  have h : code (alt (mat (vec 73))) ≠ code (f (mat (vec 73))) := by decide +kernel
  intro e
  exact h (by rw [e])

theorem altSub : (univ.image (fun X => X+alt X)) ⊆ univ.image plus := by
  have h : test (fun i =>
    let x := vec i
    let b := x+altT x
    sumT (vec (rd oldMatch (num b))) == b) = true := by decide +kernel
  intro y m
  obtain ⟨x,_,rfl⟩ := mem_image.mp m
  have v := spec h (digits (en x)).1
  rw [(digits (en x)).2] at v
  refine mem_image.mpr ⟨mat (vec (rd oldMatch (num (en x+altT (en x))))),mem_univ _,?_⟩
  exact (LeftInverse.injective undo) (beq_iff_eq.mp v)

theorem posTest (i : Fin 56) : rd pos (code (p0 (oldRow i)))=i.val := by
  have h : (List.range 56).all (fun j =>
    rd pos (num (mulT (row j) (ft (row j)))) == j) = true := by decide +kernel
  unfold code p0; rw [prod_eq]
  exact beq_iff_eq.mp (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))

variable {F : M → M}
theorem listThree (i j k : Fin 56) (u : f (oldRow j)=F (oldRow i))
    (v : p0 (oldRow k)=oldRow i*F (oldRow i)) :
    triple F (oldRow i) ∈ menu i ∧ triple F (oldRow i) ∈ menu (56+j.val) ∧
    triple F (oldRow i) ∈ menu (112+k.val) := by
  have g := incidences i j
  have w := (rowTest k).1
  have h := posTest k
  unfold code at h
  rw [v,← u,prod_eq] at w h
  let x := oldRow i
  let y := f (oldRow j)
  let p := num (mulT (en x) (en y))
  let r : Triple := (code x,code y,p)
  change (!(bit prodMask p) || ((menu i).contains r && (menu (56+j.val)).contains r &&
    (menu (112+rd pos p)).contains r))=true at g
  change bit prodMask p=true at w
  change rd pos p=k.val at h
  rw [w,h] at g
  have z : triple F (oldRow i)=r := by unfold triple code; rw [← u,prod_eq]; rfl
  rw [z]
  simpa only [Bool.not_true,Bool.false_or,Bool.and_eq_true,List.contains_iff_mem,and_assoc] using g

noncomputable def lock (F : M → M) := ∀ x, x ∉ inside → F x=f x

theorem supplies (a : Bijective F) (b : Bijective (fun x => x*F x)) (h : lock F)
    (z : ℕ) : ∃ t ∈ menu z, real F t := by
  have old (i : Fin 56) : oldRow i ∈ inside := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have g : ∀ i, i ∉ inside → i*F i=p0 i := fun i e => by rw [h _ e]; rfl
  have uf (i : Fin 56) : ∃ j, f (oldRow j)=F (oldRow i) := by
    obtain ⟨u,e⟩ := witness.1.2 (F (oldRow i))
    have y := validRow a.1 e.symm h (old i)
    obtain ⟨j,_,rfl⟩ := mem_image.mp y
    exact ⟨j,e⟩
  have vp (i : Fin 56) : ∃ k, p0 (oldRow k)=oldRow i*F (oldRow i) := by
    obtain ⟨v,e⟩ := witness.2.2 (oldRow i * F (oldRow i))
    have y := validRow b.1 (G := p0) e.symm g (old i)
    obtain ⟨k,_,rfl⟩ := mem_image.mp y
    exact ⟨k,e⟩
  have start (i : Fin 56) : ∃ t ∈ menu i, real F t := by
    obtain ⟨j,u⟩ := uf i
    obtain ⟨k,v⟩ := vp i
    exact ⟨_,(listThree i j k u v).1,oldRow i,rfl⟩
  by_cases y : z<56
  · exact start ⟨z,y⟩
  by_cases w : z<112
  · let j : Fin 56 := ⟨z-56,by omega⟩
    obtain ⟨t,e⟩ := a.2 (f (oldRow j))
    have it := validRow witness.1.1 e.symm (fun i w => (h i w).symm) (old j)
    obtain ⟨i,_,rfl⟩ := mem_image.mp it
    obtain ⟨k,v⟩ := vp i
    rw [show z=56+j.val by dsimp [j]; omega]
    exact ⟨_,(listThree i j k e.symm v).2.1,oldRow i,rfl⟩
  by_cases l : z<168
  · let k : Fin 56 := ⟨z-112,by omega⟩
    obtain ⟨t,e⟩ := b.2 (p0 (oldRow k))
    have it := validRow (F := p0) (G := fun i => i*F i) witness.2.1 e.symm
      (fun i w => (g i w).symm) (old k)
    obtain ⟨i,_,rfl⟩ := mem_image.mp it
    obtain ⟨j,u⟩ := uf i
    rw [show z=112+k.val by dsimp [k]; omega]
    exact ⟨_,(listThree i j k u e.symm).2.2,oldRow i,rfl⟩
  rw [menu,if_neg l]
  exact start 0

theorem rigidity (a : Bijective F) (b : Bijective (fun x => x*F x)) (h : lock F) :
    F=f ∨ F=alt := by
  have same (G : M → M) (lock' : lock G) (e : ∀ i : Fin 56, real F (copy G i)) : F=G := by
    funext x
    by_cases y : x ∈ inside
    · obtain ⟨i,_,rfl⟩ := mem_image.mp y
      obtain ⟨z,t⟩ := e i
      change triple F z=triple G (oldRow i) at t
      have r : z=oldRow i := code_inj (Prod.mk.inj t).1
      subst z
      exact code_inj (Prod.mk.inj (Prod.mk.inj t).2).1
    exact (h x y).trans (lock' x y).symm
  exact (checkSound menu _ _ (real F) (supplies a b h) (separate a.1 b.1) tree []
    (by simp) accepted).imp (same f (fun _ _ => rfl)) (same alt altOutside)

theorem local_iff (F : M → M) :
    (lock F ∧ Bijective F ∧ Bijective (fun x => x*F x)) ↔ F=f ∨ F=alt := by
  constructor
  · exact fun h => rigidity h.2.1 h.2.2 h.1
  rintro (rfl|rfl)
  · exact ⟨fun _ _ => rfl,witness⟩
  exact ⟨altOutside,altWorks⟩

theorem sharp (F : M → M) (h : lock F) (a : Bijective F) (b : Bijective (fun x => x*F x)) :
    (univ.image (fun x => x+F x)).card ≤ 597 := by
  rcases rigidity a b h with rfl|rfl
  · exact count.le
  exact (card_le_card altSub).trans count.le

#print axioms local_iff
#print axioms sharp
end
end Repair
