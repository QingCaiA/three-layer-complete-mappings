import Layout
namespace Two
open Bi Lift Lift.S Layers Cell
open scoped Classical
variable {G B : Type} {X Y D H I J : Nat → Prop} {a b p q r s k u v n : Nat}

def turn (q i : Nat) (c : Bool) := if c then (if i+1=q then 0 else i+1) else i

theorem turns {i j : Nat} (_l : i<q) (_r : j<q) (c : Bool) (e : turn q i c=turn q j c) : i=j := by
  cases c <;> simp only [turn,Bool.false_eq_true,↓reduceIte] at e <;> (try split at e) <;>
    (try split at e) <;> omega

theorem turnBound {i : Nat} (l : i<q) (c : Bool) : turn q i c<q := by
  unfold turn; split <;> (try split) <;> omega

theorem colors {i : Nat} (t : 2≤q) (_l : i<q) (c e : Bool)
    (h : turn q i c=turn q i e) : c=e := by
  cases c <;> cases e <;> first | rfl | (simp [turn] at h; split at h <;> omega)

theorem gap {i j : Nat} (l : i<q) (r : j<q) (g : i+2 ≤ j ∧ j+2 ≤ i+q ∨
    j+2 ≤ i ∧ i+2 ≤ j+q) (c e : Bool) (h : turn q i c=turn q j e) : False := by
  unfold turn at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> omega

structure Bands (u k p q : Nat) (i j : Nat → Nat) : Prop where
  row : ∀ t, t<k → i t<p
  col : ∀ t, t<k → j t<q
  rin : ∀ t w, t<k → w<k → i t=i w → (k≤p ∨ (t<u ↔ w<u)) → t=w
  cin : ∀ t w, t<k → w<k → j t=j w → (k≤q ∨ (t<u ↔ w<u)) → t=w
  sep : ∀ t w, t<k → w<k → i t=i w → t≠w →
    j t+2 ≤ j w ∧ j w+2 ≤ j t+q ∨ j w+2 ≤ j t ∧ j t+2 ≤ j w+q

theorem bands (two : 2≤p) (pq : p≤q) (eq : k=u+v) (uv : v≤u) (up : u≤p)
    (big : p<k → 4≤q) : ∃ i j, Bands u k p q i j := by
  by_cases h : k≤p
  · exact ⟨id,id,fun _ _ => by simp only [id]; omega,fun _ _ => by simp only [id]; omega,
      fun _ _ _ _ e _ => e,fun _ _ _ _ e _ => e,fun _ _ _ _ e n => (n e).elim⟩
  have w := big (by omega)
  by_cases e : k≤q
  · let i := fun t => if t<u then t else if u+1=q then t-u+1 else t-u
    have hv : 2 ≤ u := by omega
    refine ⟨i,id,?_,fun t a => by simp only [id]; omega,?_,fun _ _ _ _ x _ => x,?_⟩
    · intro t m; unfold i; split <;> (try split) <;> omega
    · intro t z a b m r; unfold i at m; split at m <;> (try split at m) <;> (try split at m) <;> omega
    intro t z a b m r
    simp only [id]
    unfold i at m; split at m <;> (try split at m) <;> (try split at m) <;> omega
  let i := fun t => if t<u then t else t-u
  let j := fun t => if t<u then t else if t-u+2<q then t-u+2 else t-u+2-q
  refine ⟨i,j,?_,?_,?_,?_,?_⟩
  · intro t m; unfold i; split <;> omega
  · intro t m; unfold j; split <;> (try split) <;> omega
  · intro t z a b m r; unfold i at m; split at m <;> split at m <;> omega
  · intro t z a b m r
    unfold j at m
    split at m <;> (try split at m) <;> (try split at m) <;> (try split at m) <;> omega
  intro t z a b m r
  unfold i at m
  unfold j
  split at m <;> split at m <;> split <;> (try split) <;> (try split) <;> omega

def pair (u x y t : Nat) := if t<u then x else y
def Caps (Y : Nat → Prop) (a p l m u v : Nat) :=
  u≤p ∧ v≤p ∧ (l=m → u+v≤p) ∧
  (¬ Y l → u≤a) ∧ (¬ Y m → v≤a) ∧ (l=m → ¬ Y l → u+v≤a)

theorem occ {l m j : Nat} (h : Caps Y a p l m u v) (eq : k=u+v)
    (z : ¬ Y j) : AtMost (Occ (pair u l m) k j) a := by
  obtain ⟨_,_,_,x,y,w⟩ := h
  by_cases s : l=j
  · subst j
    have b := x z
    refine ⟨id,?_,fun _ _ _ _ e => e⟩
    rintro t ⟨g,f⟩
    simp only [pair] at f
    change t<a
    split at f
    · omega
    have := w f.symm z
    omega
  have aux (t) (r : Occ (pair u l m) k j t) : u≤t ∧ t-u<a := by
    obtain ⟨g,f⟩ := r
    unfold pair at f
    split at f
    · contradiction
    have := y (f.symm ▸ z)
    omega
  exact ⟨fun t => t-u,fun t h => (aux t h).2,fun t w x y e => by
    have := (aux t x).1; have := (aux w y).1; dsimp only at e; omega⟩

theorem same {l m t w : Nat} (h : Caps Y a p l m u v)
    (e : pair u l m t=pair u l m w) : u+v≤p ∨ (t<u ↔ w<u) := by
  by_cases f : l=m
  · exact .inl (h.2.2.1 f)
  unfold pair at e
  split at e <;> split at e <;> grind

def Edge (P : Nat → Nat → Prop) (D H : Nat → Prop) (l j : Nat) := P l j ∧ ¬ H l ∧ ¬ D j

theorem flat {P : Nat → Nat → Prop} {l j m n : Nat}
    (sx : Sz X p) (sy : Sz Y q) (two : 2≤p) (pq : p≤q) (big : p<k → 4≤q)
    (one : Edge P D H l j) (other : Edge P D H m n)
    (left : Caps Y a p l m u v) (right : Caps X b q j n u v)
    (eq : k=u+v) (uv : v≤u) :
    ∃ d, Plan P X Y D H a b p q k d := by
  obtain ⟨i,w,t⟩ := bands two pq eq uv left.1 big
  obtain ⟨I,mi,ii⟩ := (Sz.range p).embed sx (Nat.le_refl p)
  obtain ⟨J,mj,ij⟩ := (Sz.range q).embed sy (Nat.le_refl q)
  let d : Map2 := ⟨k,u,fun t => I (i t),fun t c => J (turn q (w t) c),pair u l m,pair u j n⟩
  have ir (x y) (g : x<k) (h : y<k) (e : d.i x=d.i y) : i x=i y :=
    ii _ _ (t.row _ g) (t.row _ h) e
  have jc (x y c f) (g : x<k) (h : y<k) (e : d.m x c=d.m y f) :
      turn q (w x) c=turn q (w y) f :=
    ij _ _ (turnBound (t.col _ g) _) (turnBound (t.col _ h) _) e
  have ix (x) (h : x<k) : X (d.i x) := mi _ (t.row x h)
  refine ⟨d,Nat.le_refl _,?_,ix,fun _ h => .inl (ix _ h),fun _ _ h =>
    mj _ (turnBound (t.col _ h) _),?_,?_,?_,?_,?_,fun _ h => occ left eq h,
    fun _ h => .inl (occ right eq h)⟩
  · intro z _
    simp only [d,pair]
    split
    · exact one
    exact other
  · intro x y c f g h e r
    have z := ir x y g h e
    have s := jc x y c f g h r
    by_cases l : x=y
    · subst y
      exact ⟨rfl,colors (by omega) (t.col _ g) _ _ s⟩
    exact (gap (t.col _ g) (t.col _ h) (t.sep _ _ g h z l) _ _ s).elim
  · intro x y g h e r
    exact t.rin _ _ g h (ir _ _ g h e) ((same left r).imp_left (fun z => eq.symm ▸ z))
  · intro x y c g h e r
    exact t.cin _ _ g h (turns (t.col _ g) (t.col _ h) _ (jc _ _ _ _ g h e))
      ((same right r).imp_left (fun z => eq.symm ▸ z))
  · intro x y g h e
    exact t.rin _ _ g h (ir _ _ g h e)
  intro x y c g h e
  exact t.cin _ _ g h (turns (t.col _ g) (t.col _ h) _ (jc _ _ _ _ g h e))
end Two
