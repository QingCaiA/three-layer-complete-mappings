import Tight

namespace Compact.Steps
open Layers Lift Lift.S
open scoped Classical

variable {G : Type} {P : Nat → Nat → Prop} {a : Nat → Nat}

def Duty (P : Nat → Nat → Prop) (a : Nat → Nat) (i : Nat) :=
  ¬ Grid.Wide P ∧ Grid.Miss a i

def Supply (P : Nat → Nat → Prop) (a f : Nat → Nat) : Prop :=
  (∀ i, Duty P a i → Grid.Deep P (f i)) ∧
  ∀ i t, Duty P a i → Duty P a t → f i = f t → i = t

theorem reserve (cap : Grid.Wide P ∨ Plus P a) (j : Nat) :
    ∃ f, Supply P a f ∧ ∀ i, Duty P a i → f i ≠ j := by
  rcases cap with w|e
  · exact ⟨id,⟨fun _ h => (h.1 w).elim,fun _ _ _ _ eq => eq⟩,fun _ h => (h.1 w).elim⟩
  let b := fun u (_ : Nat) => a u
  have gap (i) : Grid.Gap b i ↔ Grid.Miss a i :=
    ⟨fun g ⟨t,v⟩ => g t 0 v,fun h t _ v => h ⟨t,v⟩⟩
  have key (i) : Grid.Key b i → Grid.Miss a i ∨ i = a 0 :=
    fun h => h.imp (gap i).mp id
  obtain ⟨g,h,t⟩ := e
  have extra : Grid.Extra (fun l k => P k l) b :=
    ⟨g,fun i h' => h i (key i h'),fun i u x y => t i u (key i x) (key u y)⟩
  obtain ⟨f,v,w⟩ := Grid.Vert.avoid extra j
  exact ⟨f,⟨fun i d => v.1 i ((gap i).mpr d.2),
    fun i u x y => v.2 i u ((gap i).mpr x.2) ((gap u).mpr y.2)⟩,
    fun i x => w i ((gap i).mpr x.2)⟩

theorem high (nw : ¬ Grid.Wide P) (cap : Grid.Wide P ∨ Plus P a) (n : Nat) :
    ∃ j, n < j ∧ ¬ Grid.Deep P j ∧ ∃ s, a s = j := by
  obtain ⟨_,k,_,small⟩ := Grid.narrow nw
  obtain ⟨f,v,_⟩ := reserve cap 0
  obtain ⟨r,bd⟩ := Grid.finiteSlots k (Grid.Miss a) (fun u => by
    obtain ⟨π,h,e⟩ := Grid.extendPrefix (Grid.Miss a) f
      (fun i j x y => v.2 i j ⟨nw,x⟩ ⟨nw,y⟩) (u+1)
    exact ⟨π,h.1,fun i t x => by
      rw [e i (by omega) x]
      exact small _ (v.1 i ⟨nw,x⟩)⟩)
  refine ⟨n+k+r+1,by omega,fun h => ?_,Classical.byContradiction fun h => ?_⟩
  · have := small _ h
    omega
  · have := bd _ h
    omega

abbrev Net (G : Type) := Nat → G → Nat → Nat → G → S G → Prop
def Out (r : Net G) (i : Nat) (g : G) (m : Nat) := ∃ j y L, r i g m j y L
def Right (r : Net G) (j : Nat) (y : G) (m : Nat) := ∃ i g L, r i g m j y L
def Left (r : Net G) (L : S G) := ∃ i g m j y, r i g m j y L
def Ext (r s : Net G) := ∀ ⦃i g m j y L⦄, r i g m j y L → s i g m j y L

def height : S G → Nat
  | mid _ _ l => l
  | top _ k _ => k
  | bot .. => 0

def Place (P : Nat → Nat → Prop) (i : Nat) (L : S G) :=
  (∃ x l, L = mid i x l) ∨ (¬ Grid.Wide P ∧ ∃ t k, L = top t k 0)

def Protect (P : Nat → Nat → Prop) (a : Nat → Nat) (r : Net G)
    (m : Nat) (f : Nat → Nat) :=
  Supply P a f ∧ ∀ i g, Duty P a i → Right r (f i) g m → Out r i g m

structure Good (P : Nat → Nat → Prop) (a : Nat → Nat)
    (p : S G → S G → S G) (r : Net G) : Prop where
  bd : ∃ n, ∀ ⦃i g m j y L⦄, r i g m j y L → i ≤ n ∧ m ≤ n ∧ j ≤ n ∧ height L ≤ n
  ok : ∀ ⦃i g m j y L⦄, r i g m j y L → Place P i L ∧ p L (mid j y m) = mid i g m
  out : ∀ ⦃i g m j y L k z K⦄, r i g m j y L → r i g m k z K → j = k ∧ y = z ∧ L = K
  right : ∀ ⦃i g m j y L t u K⦄, r i g m j y L → r t u m j y K → i = t ∧ g = u
  left : ∀ ⦃i g m j y L t u n k z⦄, r i g m j y L → r t u n k z L → i = t ∧ g = u ∧ m = n
  res : ∀ m, ∃ f, Protect P a r m f

variable {r s : Net G} {p : S G → S G → S G}

def put (r : Net G) (i : Nat) (g : G) (m j : Nat) (y : G) (L : S G) : Net G :=
  fun t u n k z K => r t u n k z K ∨ t = i ∧ u = g ∧ n = m ∧ k = j ∧ z = y ∧ K = L

theorem empty (p : S G → S G → S G) (cap : Grid.Wide P ∨ Plus P a) :
    Good P a p (fun _ _ _ _ _ _ => False) := by
  obtain ⟨f,h,_⟩ := reserve cap 0
  exact ⟨⟨0,fun _ _ _ _ _ _ z => z.elim⟩,fun _ _ _ _ _ _ z => z.elim,
    fun _ _ _ _ _ _ _ _ _ z => z.elim,fun _ _ _ _ _ _ _ _ _ z => z.elim,
    fun _ _ _ _ _ _ _ _ _ _ _ z => z.elim,
    fun _ => ⟨f,h,fun _ _ _ ⟨_,_,_,z⟩ => z.elim⟩⟩

theorem insert (v : Good P a p r) {i m j : Nat} {g y : G} {L : S G} {f : Nat → Nat}
    (pl : Place P i L) (prod : p L (mid j y m) = mid i g m)
    (o : ¬ Out r i g m) (c : ¬ Right r j y m) (b : ¬ Left r L)
    (keep : Protect P a r m f)
    (spend : ∀ t, Duty P a t → f t = j → Out r t y m ∨ (i = t ∧ g = y)) :
    ∃ s, Good P a p s ∧ Ext r s ∧ s i g m j y L := by
  refine ⟨put r i g m j y L,?_,fun _ _ _ _ _ _ h => .inl h,.inr ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  constructor
  · obtain ⟨n,h⟩ := v.bd
    refine ⟨n+i+m+j+height L,?_⟩
    rintro t u d k z K (w|⟨rfl,_,rfl,rfl,_,rfl⟩)
    · have := h w
      omega
    · omega
  · rintro t u d k z K (w|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)
    · exact v.ok w
    · exact ⟨pl,prod⟩
  · rintro t u d k z K k' z' K' (w|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) (h|h)
    · exact v.out w h
    · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      exact (o ⟨_,_,_,w⟩).elim
    · exact (o ⟨_,_,_,h⟩).elim
    · exact ⟨h.2.2.2.1.symm,h.2.2.2.2.1.symm,h.2.2.2.2.2.symm⟩
  · rintro t u d k z K t' u' K' (w|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) (h|h)
    · exact v.right w h
    · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      exact (c ⟨_,_,_,w⟩).elim
    · exact (c ⟨_,_,_,h⟩).elim
    · exact ⟨h.1.symm,h.2.1.symm⟩
  · rintro t u d k z K t' u' d' k' z' (w|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) (h|h)
    · exact v.left w h
    · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      exact (b ⟨_,_,_,_,_,w⟩).elim
    · exact (b ⟨_,_,_,_,_,h⟩).elim
    · exact ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm⟩
  · intro n
    have old {t u} (h : Out r t u n) : Out (put r i g m j y L) t u n := by
      obtain ⟨k,z,K,w⟩ := h
      exact ⟨k,z,K,.inl w⟩
    by_cases e : n = m
    · subst n
      refine ⟨f,keep.1,?_⟩
      rintro t u d ⟨k,z,K,(h|h)⟩
      · exact old (keep.2 t u d ⟨_,_,_,h⟩)
      · obtain ⟨_,_,_,eq,rfl,_⟩ := h
        rcases spend t d eq with w|⟨rfl,rfl⟩
        · exact old w
        · exact ⟨_,_,_,.inr ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
    · obtain ⟨a',v',t⟩ := v.res n
      refine ⟨a',v',?_⟩
      rintro k z d ⟨x,w,K,(h|h)⟩
      · exact old (t k z d ⟨_,_,_,h⟩)
      · exact (e h.2.2.1).elim

end Compact.Steps
