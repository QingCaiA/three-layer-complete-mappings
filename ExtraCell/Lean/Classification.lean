import VerticalPairs
import VerticalNeed
import Vertical
import RightFill

namespace Grid
open Layers S

variable {P : Nat → Nat → Prop} {a : Nat → Nat} {b : Nat → Nat → Nat}

theorem verticalSufficient (h : Support P) (c : Linked P a b) (hb : ¬ Omits b)
    (e : Extra P b) : HasCM (op P a b) := by
  obtain ⟨E,g⟩ := verticalRoute h e
  obtain ⟨l,r,hl,inj,shape,sur,eq⟩ := makePairs c hb g
  obtain ⟨R,bij,midR,topR,botR⟩ := rightFill r inj shape sur
  let L := fun i m => mid i (l i m)
  have lab {i m j n} (u : L i m = L j n) : i = j ∧ m = n := by
    obtain ⟨rfl,v⟩ := mid.inj u
    exact ⟨rfl,hl _ v⟩
  have hbL := leftBij (r := L) (fun i m => .inr ⟨l i m,rfl⟩) lab
  apply assemble hbL bij
  intro z
  cases z with
  | top i m n =>
    obtain ⟨t,ht⟩ := topR i m n
    rw [ht]
    rfl
  | mid i m =>
    rw [midR]
    exact eq i m
  | bot i m n =>
    rw [botR]
    cases left L (bot i m n) <;> rfl

/-- No finiteness condition on the image of either projection. -/
theorem classification (h : Support P) (c : Linked P a b) :
    HasCM (op P a b) ↔ Wide P ∨ Fits P a ∨ Extra P b := by
  constructor
  · intro cm
    by_cases w : Wide P
    · exact .inl w
    by_cases u : Omits b
    · exact .inr (.inl ((capacityIff.mp (necessary u cm)).resolve_left w))
    · exact .inr (.inr (verticalNecessary w u c cm))
  · rintro (w|q|e)
    · exact sufficient c (makePlan h (.inl w))
    · exact sufficient c (makePlan h (capacityIff.mpr (.inr q)))
    · by_cases w : Wide P
      · exact sufficient c (makePlan h (.inl w))
      exact verticalSufficient h c (fewGaps w e) e

/-- Coordinate form of every homomorphism from the upper rectangular
band into the nonzero part of the Rees principal factor. -/
def Hom (P : Nat → Nat → Prop) (d : Nat → Nat → Nat → Nat × Nat) : Prop :=
  ∀ i m n j u v, P (d i m n).2 (d j u v).1 ∧
    d i u v = ((d i m n).1,(d j u v).2)

theorem homIff (d : Nat → Nat → Nat → Nat × Nat) :
    Hom P d ↔ ∃ a b, Linked P a b ∧ ∀ i m n, d i m n = (a i,b m n) := by
  constructor
  · intro h
    exact ⟨fun i => (d i 0 0).1,fun m n => (d 0 m n).2,
      fun m n i => (h 0 m n i 0 0).1,fun i m n => (h i 0 0 0 m n).2⟩
  · rintro ⟨a,b,h,e⟩ i m n j u v
    rw [e,e,e]
    exact ⟨h m n j,rfl⟩

def fixed (_ _ : Nat) := 0

theorem fixedOmits : Omits fixed :=
  fun d => ⟨d+1,Nat.lt_succ_self _,fun _ _ => Nat.zero_ne_add_one _⟩

theorem horizontalThreshold {k : Nat} (hk : 0 < k) (m : Nat) :
    HasCM (op (Cross k) (shift m) fixed) ↔ m ≤ k := by
  have c : Linked (Cross k) (shift m) fixed := fun _ _ _ => .inl rfl
  exact (criterion (crossSupport hk) c fixedOmits).trans (threshold k m)

/-- Transposing the support and changing the other projection costs one
additional rich row, even if the omitted suffix set is empty. -/
def dual (k l j : Nat) := j = 0 ∨ l < k

def tailMap (r m _ : Nat) := m + r

def constant (_ : Nat) := 0

theorem dualSupport {k : Nat} (hk : 0 < k) : Support (dual k) :=
  ⟨fun _ => ⟨0,.inr hk⟩,fun _ => ⟨0,.inl rfl⟩⟩

theorem tailKey (r m : Nat) : Key (tailMap r) m ↔ m < r+1 := by
  constructor
  · rintro (u|e)
    · have s := u (m-r) 0
      unfold tailMap at s
      omega
    · unfold tailMap at e
      omega
  · intro h
    by_cases t : m = r
    · exact .inr (by simp [t,tailMap])
    exact .inl (fun u v => by unfold tailMap; omega)

theorem dualNoFit (k : Nat) : ¬ Fits (dual k) constant := by
  rintro ⟨f,deep,inj⟩
  have miss (i) (h : 0 < i) : Miss constant i := fun ⟨_,e⟩ => Nat.ne_of_gt h e.symm
  have eq (i) (h : 0 < i) : f i = 0 := by
    obtain ⟨_,hl,p⟩ := deep i (miss i h) k
    exact p.resolve_right (by omega)
  have bad := inj 1 2 (miss 1 (by omega)) (miss 2 (by omega))
    ((eq 1 (by omega)).trans (eq 2 (by omega)).symm)
  omega

theorem verticalThreshold {k : Nat} (hk : 0 < k) (r : Nat) :
    HasCM (op (dual k) constant (tailMap r)) ↔ r+1 ≤ k := by
  have c : Linked (dual k) constant (tailMap r) := fun _ _ _ => .inl rfl
  have nw : ¬ Wide (dual k) := transposeNarrow (crossNarrow k)
  rw [classification (dualSupport hk) c]
  constructor
  · intro t
    obtain ⟨f,h,u⟩ := (t.resolve_left nw).resolve_left (dualNoFit k)
    exact sizeBound _ _ f (fun i e => (crossDeep k _).mp (h i ((tailKey r i).mpr e)))
      (fun i j p q => u i j ((tailKey r i).mpr p) ((tailKey r j).mpr q))
  · intro le
    exact .inr (.inr ⟨id,fun i e =>
      (crossDeep k i).mpr (Nat.lt_of_lt_of_le ((tailKey r i).mp e) le),fun _ _ _ _ eq => eq⟩)

end Grid
