import Strict

namespace Bi.TwinCross
open Layers Lift

def small (l : Nat) := if l = 0 then 0 else 1

def large (l : Nat) := if l % 2 = 0 then l else 2

variable {G : Type} [Grp G] (q : Nat → Nat → G)

/- A correcting right multiplier extends both examples to arbitrary
   sandwich labels. It is the identity on each fixed row. -/
def act (b : Nat → Nat) : Act G where
  dom _ _ := True
  a _ j := j
  u _ _ := Grp.one
  ran _ _ := True
  b _ l := b l
  v _ l := q l 0 * Grp.inv (q (b l) 0)

theorem law (b : Nat → Nat) (idem : ∀ l, b (b l) = b l)
    (zero : ∀ l, b l = 0 ↔ l = 0) :
    Law (Grid.Cross 1) q (act q b) where
  ld _ _ _ := ⟨fun _ => ⟨trivial,trivial⟩,fun _ => trivial⟩
  left _ _ _ _ := ⟨rfl,(Grp.one_mul _).symm⟩
  rd _ _ _ := ⟨fun _ => ⟨trivial,trivial⟩,fun _ => trivial⟩
  right _ _ l _ := by
    refine ⟨(idem l).symm,?_⟩
    simp only [act,idem,Grp.mul_inv,Grp.mul_one]
  link _ l j := by simp only [act,Grid.Cross,zero]
  label _ l j _ h := by
    change l = 0 ∨ j < 1 at h
    rcases h with rfl|d
    · simp only [act,(zero 0).mpr rfl,Grp.mul_inv,Grp.one_mul,Grp.mul_one]
    · have e : j = 0 := by omega
      simp only [act,e,Grp.assoc,Grp.inv_mul,Grp.mul_one]

theorem lawSmall : Law (Grid.Cross 1) q (act q small) := by
  apply law
  · intro l
    unfold small
    split <;> simp
  intro l
  simp [small]

theorem lawLarge : Law (Grid.Cross 1) q (act q large) := by
  apply law
  · intro l
    unfold large
    split <;> simp_all
  intro l
  unfold large
  split <;> omega

theorem gapSmall : Gaps (act q small) := by
  intro n
  refine ⟨n+2,by omega,fun _ l _ => ?_⟩
  change small l ≠ n+2
  unfold small
  split <;> omega

theorem gapLarge : Gaps (act q large) := by
  intro n
  refine ⟨2*n+1,by omega,fun _ l _ => ?_⟩
  change large l ≠ 2*n+1
  unfold large
  split <;> omega

theorem fewSmall : ¬ ManyR (act q small) := by
  intro h
  obtain ⟨_,l,gt,_⟩ := h 1
  change 1 < small l at gt
  unfold small at gt
  split at gt <;> omega

theorem manyLarge : ManyR (act q large) := by
  intro n
  refine ⟨(0,0,0),2*n+2,?_,trivial⟩
  change n < large (2*n+2)
  unfold large
  split <;> omega

theorem sources (b : Nat → Nat) (i j : Nat) : Reach (act q b) i j ↔ j = i := by
  constructor
  · intro h
    obtain ⟨_,_,_,e⟩ := h 0
    exact e
  rintro rfl n
  exact ⟨(0,n+1,0),codeBig 0 n,trivial,rfl⟩

theorem hall (b : Nat → Nat) : Hall (Grid.Cross 1) (act q b) := by
  intro X _
  exact ⟨id,fun i x => .inr ⟨i,x,(sources q b i i).mpr rfl⟩,fun _ _ _ _ h => h⟩

theorem notStrict (b : Nat → Nat) : ¬ Strict (Grid.Cross 1) (act q b) := by
  intro h
  obtain ⟨_,u,_⟩ := h (fun i => i = 0) ⟨0,fun _ e => Nat.le_of_eq e⟩ 0
  obtain ⟨v,ne⟩ := u 0 rfl
  apply ne
  rcases v with d|⟨i,rfl,r⟩
  · have := (Grid.crossDeep 1 _).mp d
    omega
  exact (sources q b _ _).mp r

end Bi.TwinCross
