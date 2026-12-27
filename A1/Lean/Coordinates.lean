import FiniteCase
import Grid

/-!
Coordinates of the actual Green classes. The intersection of the row of
x with the column of y can be reached from x on its right and from y on
its left.  This does not require the product xy to lie in that class.
-/

namespace Layers

variable {S : Type} {op : S → S → S} {rank row col : S → Nat}

structure Lines (op : S → S → S) (rank row col : S → Nat) : Prop where
  right : ∀ x y, R op x y ↔ rank x = rank y ∧ row x = row y
  left : ∀ x y, L op x y ↔ rank x = rank y ∧ col x = col y
  cell : ∀ x y, H op x y ↔ x = y
  block : ∀ x y, D op x y ↔ rank x = rank y

theorem linesOfGrid (g : Graded op rank) (u : LocalUnits op rank)
    (unique : ∀ x y, rank x = rank y → row x = row y → col x = col y → x = y)
    (project : ∀ x y, rank x = rank y → rank (op x y) = rank x →
      row (op x y) = row x ∧ col (op x y) = col y)
    (reach : ∀ x y, rank x = rank y → ∃ z, rank z = rank x ∧ row z = row x ∧
      col z = col y ∧ rightIdeal op x z ∧ leftIdeal op y z) :
    Lines op rank row col := by
  have goR {x y} (e : rank x = rank y) (r : row x = row y) : rightIdeal op x y := by
    obtain ⟨z,hz,rz,cz,k,_⟩ := reach x y e
    exact unique z y (hz.trans e) (rz.trans r) cz ▸ k
  have goL {x y} (e : rank x = rank y) (c : col x = col y) : leftIdeal op y x := by
    obtain ⟨z,hz,rz,cz,_,k⟩ := reach x y e
    exact unique z x hz rz (cz.trans c.symm) ▸ k
  have rr (x y) : R op x y ↔ rank x = rank y ∧ row x = row y := by
    constructor
    · intro h
      obtain ⟨e,⟨b,hb,k⟩,_⟩ := (rIff g u x y).mp h
      have t := (project x b hb.symm ((congrArg rank k).trans e.symm)).1
      exact ⟨e,t.symm.trans (congrArg row k)⟩
    · rintro ⟨e,r⟩
      funext z
      exact propext ⟨rightTrans g (goR e.symm r.symm),rightTrans g (goR e r)⟩
  have ll (x y) : L op x y ↔ rank x = rank y ∧ col x = col y := by
    constructor
    · intro h
      obtain ⟨e,⟨a,ha,k⟩,_⟩ := (lIff g u x y).mp h
      have t := (project a x ha (by rw [k,ha,e])).2
      exact ⟨e,t.symm.trans (congrArg col k)⟩
    · rintro ⟨e,c⟩
      funext z
      exact propext ⟨leftTrans g (goL e c),leftTrans g (goL e.symm c.symm)⟩
  refine ⟨rr,ll,?_,?_⟩
  · intro x y
    unfold H
    rw [rr,ll]
    exact ⟨fun h => unique x y h.1.1 h.1.2 h.2.2, by rintro rfl; exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩⟩
  · intro x y
    constructor
    · rintro ⟨z,r,l⟩
      exact ((rr x z).mp r).1.trans ((ll z y).mp l).1
    · intro e
      obtain ⟨z,hz,rz,cz,_,_⟩ := reach x y e
      exact ⟨z,(rr x z).mpr ⟨hz.symm,rz.symm⟩,(ll z y).mpr ⟨hz.trans e,cz⟩⟩

end Layers

namespace Small
open Layers S M

def row : S → Nat
  | top p => p.1.val
  | mid (cell i _) => i.val
  | mid zero => 0
  | bot _ => 0

def col : S → Nat
  | top p => p.2
  | mid (cell _ a) => a.toNat
  | mid zero => 0
  | bot n => n

theorem coordinates (σ : Fin 4 → Fin 4) : Lines (op σ) rank row col := by
  refine linesOfGrid (graded σ) (units σ) ?_ ?_ ?_
  · intro x y e r c
    rcases x with ⟨i,t⟩|(_|⟨i,_|_⟩)|n <;> rcases y with ⟨j,s⟩|(_|⟨j,_|_⟩)|m <;>
      simp [rank,row,col] at e r c ⊢ <;> first | omega | constructor <;> omega
  · intro x y e k
    rcases x with p|(_|⟨i,a⟩)|n <;> rcases y with q|(_|⟨j,b⟩)|m <;>
      simp [rank] at e <;> try exact ⟨rfl,rfl⟩
    by_cases h : a = false ∨ j = 0 <;> simp [op,rees,h,rank,row,col] at k ⊢
  · intro x y e
    rcases x with ⟨i,t⟩|(_|⟨i,a⟩)|n <;> rcases y with ⟨j,s⟩|(_|⟨j,b⟩)|m <;>
      simp [rank] at e
    · exact ⟨top (i,s),rfl,rfl,rfl,.inr ⟨top (j,s),rfl⟩,.inr ⟨top (i,t),rfl⟩⟩
    · exact ⟨mid zero,rfl,rfl,rfl,.inl rfl,.inl rfl⟩
    · exact ⟨mid (cell i b),rfl,rfl,rfl,
        .inr ⟨mid (cell 0 b),by simp [op,rees]⟩,.inr ⟨mid (cell i false),rfl⟩⟩
    · exact ⟨bot m,rfl,rfl,rfl,.inr ⟨bot m,rfl⟩,.inl rfl⟩

end Small

namespace Grid
open Layers S

def row : S → Nat
  | top i _ _ => i
  | mid i _ => i
  | bot .. => 0

def col : S → Nat
  | top _ l n => code (l,n)
  | mid _ l => l
  | bot i l n => code (i,code (l,n))

theorem coordinates {P : Nat → Nat → Prop} (a : Nat → Nat) (b : Nat → Nat → Nat)
    (h : Support P) (c : Linked P a b) :
    Lines (op P a b) rank row col := by
  refine linesOfGrid (graded a b h c) (unitsOfRegular (graded a b h c) (regular a b h)) ?_ ?_ ?_
  · intro x y e r c
    cases x <;> cases y <;> simp [rank,row,col,codeInjective.eq_iff] at e r c ⊢ <;> grind
  · intro x y e k
    rcases x with ⟨i,t,n⟩|⟨i,l⟩|⟨i,t,n⟩ <;> rcases y with ⟨j,s,m⟩|⟨j,v⟩|⟨j,s,m⟩ <;>
      simp [rank] at e <;> try exact ⟨rfl,rfl⟩
    by_cases p : P l j <;> simp [op,p,rank,row,col,base] at k ⊢
  · intro x y e
    rcases x with ⟨i,t,n⟩|⟨i,l⟩|⟨i,t,n⟩ <;> rcases y with ⟨j,s,m⟩|⟨j,v⟩|⟨j,s,m⟩ <;>
      simp [rank] at e
    · exact ⟨top i s m,rfl,rfl,rfl,.inr ⟨top j s m,rfl⟩,.inr ⟨top i t n,rfl⟩⟩
    · obtain ⟨k,p⟩ := h.rows l
      obtain ⟨q,t⟩ := h.cols j
      exact ⟨mid i v,rfl,rfl,rfl,
        .inr ⟨mid k v,by simp [op,p]⟩,.inr ⟨mid i q,by simp [op,t]⟩⟩
    · exact ⟨bot j s m,rfl,rfl,rfl,.inr ⟨bot j s m,rfl⟩,.inl rfl⟩

end Grid
