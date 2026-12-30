import Bands
namespace Two
open Bi Lift Lift.S Layers Cell
open scoped Classical
variable {G B : Type} {X Y D H I J : Nat → Prop} {a b p q r s k u v n : Nat}

def edgeAt (p k l m t : Nat) := if p≤t ∧ t<k then m else l

theorem hitOcc {l m j : Nat} (h : Y l) (z : ¬ Y j) (e : k=p+b+1) :
    AtMost (Occ (edgeAt p k l m) (k+1) j) (b+1) ∧
    (j=m ∨ AtMost (Occ (edgeAt p k l m) (k+1) j) a) := by
  have aux (t) (v : Occ (edgeAt p k l m) (k+1) j t) : p≤t ∧ t<k ∧ j=m := by
    obtain ⟨_,u⟩ := v
    unfold edgeAt at u
    split at u
    · exact ⟨(by omega),(by omega),u.symm⟩
    exact (z (u ▸ h)).elim
  constructor
  · refine ⟨fun t => t-p,fun t v => ?_,fun t w u v r => ?_⟩
    · have := aux t v; dsimp only; omega
    have := (aux _ u).1; have := (aux _ v).1; dsimp only at r; omega
  by_cases i : j=m
  · exact .inl i
  exact .inr ⟨id,fun _ h => (i (aux _ h).2.2).elim,fun _ _ _ _ e => e⟩

def outer (p q b k t : Nat) (c : Bool) :=
  if k≤q then b+1+turn p t c else turn q (t+1) c

theorem outIn {t w : Nat} {c : Bool} (pq : p<q) (h : t<p) (g : w<p)
    (z : outer p q b k t c=outer p q b k w c) : t=w := by
  unfold outer at z; split at z
  · exact turns h g _ (Nat.add_left_cancel z)
  have := turns (show t+1<q by omega) (show w+1<q by omega) _ z; omega

theorem outNe {t : Nat} {c : Bool} (pq : p<q) (hb : 0<b) (h : t<p)
    (z : outer p q b k t c=turn q 0 c) : False := by
  unfold outer at z; split at z
  · have g : turn q 0 c≤1 := by unfold turn; split <;> (try split) <;> omega
    omega
  have := turns (show t+1<q by omega) (show 0<q by omega) _ z; omega

def col (p q b k t : Nat) (c : Bool) :=
  if t<p then outer p q b k t c else if t<k then turn (b+1) (t-p) c else turn q 0 c

theorem disjoint {h : Nat} (g : b+4≤q) (r : h≤b) (c e : Bool)
    (u : outer p q b k (h+1) c = turn (b+1) h e) : False := by
  unfold outer at u; split at u
  · have := turnBound (show h<b+1 by omega) e; omega
  unfold turn at u
  split at u <;> (try split at u) <;> (try split at u) <;> (try split at u) <;> omega

theorem spare {P : Nat → Nat → Prop} {l j m n : Nat}
    (sx : Sz X p) (sy : Sz Y q) (hb : 0<b)
    (pq : p<q) (ba : b<a) (ap : a<p) (g : b+4≤q)
    (one : Edge P D H l j) (other : Edge P D H m n)
    (live : ¬ Y m) (hot : ¬ X n) (miss : Y l) (cold : X j)
    (eq : k=p+b+1) : ∃ d, Plan P X Y D H a b p q k d := by
  obtain ⟨I,mi,ii⟩ := (Sz.range p).embed sx (Nat.le_refl p)
  obtain ⟨J,mj,ij⟩ := (Sz.range q).embed sy (Nat.le_refl q)
  let row := fun t => if t<p then t else t-p+1
  let i := fun t => if t<k then I (row t) else n
  let z := col p q b k
  let d : Map2 := ⟨k+1,p,i,fun t c => J (z t c),edgeAt p k l m,edgeAt p k j n⟩
  have r (t) (h : t<k) : row t<p := by unfold row; split <;> omega
  have ix (t) (h : t<k) : X (d.i t) := by
    simp only [d,i,ite_eq_left h]; exact mi _ (r t h)
  have bound (t c) : z t c<q := by
    unfold z col; split
    · unfold outer; split
      · have := turnBound (show t<p by omega) c; omega
      exact turnBound (by omega) c
    split
    · exact Nat.lt_of_lt_of_le (turnBound (show t-p<b+1 by omega) c) (by omega)
    exact turnBound (by omega) c
  have rw1 (t w) (h : t<k) (e : d.i t=d.i w) : w<k ∧ row t=row w := by
    by_cases f : w<k
    · simp only [d,i,ite_eq_left h,ite_eq_left f] at e
      exact ⟨f,ii _ _ (r _ h) (r _ f) e⟩
    have a := ix _ h
    rw [e] at a
    simp only [d,i,ite_eq_right f] at a
    exact (hot a).elim
  have rw2 (t w) (a' : t<k) (_b' : w<k) (e : d.i t=d.i w) (h : t<p ↔ w<p) : t=w := by
    have a := (rw1 _ _ a' e).2
    unfold row at a; split at a <;> split at a <;> omega
  have cw (t w c e) (a : d.m t c=d.m w e) : z t c=z w e :=
    ij _ _ (bound _ _) (bound _ _) a
  have samecol (t w c) (e : d.m t c=d.m w c) (h : t<p ↔ w<p) (l : t<k ↔ w<k)
      (u : t<k+1) (v : w<k+1) : t=w := by
    have f := cw _ _ _ _ e
    unfold z col at f
    by_cases m : t<p
    · rw [ite_eq_left m,ite_eq_left (h.mp m)] at f
      exact outIn pq m (h.mp m) f
    rw [ite_eq_right m,ite_eq_right (mt h.mpr m)] at f
    by_cases n : t<k
    · rw [ite_eq_left n,ite_eq_left (l.mp n)] at f
      have := turns (by omega) (by omega) c f
      omega
    omega
  have ne : l≠m := fun w => live (w ▸ miss)
  have neq : j≠n := fun w => hot (w ▸ cold)
  have common (t w) (h : t<k+1) (h' : w<k+1) (v : d.i t=d.i w) :
      t=w ∨ (t<k ∧ w<k ∧ row t=row w) := by
    by_cases u : t<k
    · exact .inr ⟨u,rw1 _ _ u v⟩
    by_cases u' : w<k
    · exact (u (rw1 _ _ u' v.symm).1).elim
    exact .inl (by omega)
  refine ⟨d,Nat.le_succ k,?_,ix,?_,fun _ _ _ => mj _ (bound _ _),?_,?_,?_,?_,?_,?_,?_⟩
  · intro t _
    simp only [d,edgeAt]; split
    · exact other
    exact one
  · intro t _
    by_cases z : t<k
    · exact .inl (ix t z)
    simp only [d,i,ite_eq_right z]
    exact .inr ⟨m,other.2.1,other.1⟩
  · intro t w c e u v ir jr
    have f := cw _ _ _ _ jr
    have same (t) (f : z t c=z t e) : c=e := by
      unfold z col at f
      split at f
      · unfold outer at f; split at f
        · exact colors (by omega) (show t<p by omega) _ _ (Nat.add_left_cancel f)
        exact colors (by omega) (by omega) _ _ f
      split at f
      · exact colors (by omega) (by omega) _ _ f
      exact colors (by omega) (by omega) _ _ f
    rcases common _ _ u v ir with rfl|⟨s,t',a⟩
    · exact ⟨rfl,same _ f⟩
    by_cases h : t<p ↔ w<p
    · have p := rw2 t w s t' ir h; subst w; exact ⟨rfl,same _ f⟩
    unfold z col at f
    unfold row at a
    by_cases y : t<p
    · rw [ite_eq_left y,ite_eq_right (show ¬w<p by omega),ite_eq_left t'] at f
      rw [ite_eq_left y,ite_eq_right (show ¬w<p by omega)] at a
      rw [a] at f
      exact (disjoint g (show w-p≤b by omega) _ _ f).elim
    rw [ite_eq_right y,ite_eq_left s,ite_eq_left (show w<p by omega)] at f
    rw [ite_eq_right y,ite_eq_left (show w<p by omega)] at a
    rw [← a] at f
    exact (disjoint g (show t-p≤b by omega) _ _ f.symm).elim
  · intro t w h e r g
    rcases common _ _ h e r with l|⟨s,v,_⟩
    · exact l
    apply rw2 _ _ s v r
    simp only [d,edgeAt] at g
    split at g <;> split at g <;> grind
  · intro t w c h e j' r
    simp only [d,edgeAt] at r
    by_cases x : p≤t ∧ t<k
    · have y : p≤w ∧ w<k := by split at r <;> split at r <;> grind
      exact samecol _ _ _ j' (by omega) (by omega) h e
    have y : ¬ (p≤w ∧ w<k) := by split at r <;> split at r <;> grind
    have f := cw _ _ _ _ j'
    unfold z col at f
    by_cases a : t<p ↔ w<p
    · exact samecol _ _ _ j' a (by omega) h e
    by_cases m : t<p
    · rw [ite_eq_left m,ite_eq_right (show ¬w<p by omega),ite_eq_right (show ¬w<k by omega)] at f
      exact (outNe pq hb m f).elim
    rw [ite_eq_right m,ite_eq_right (show ¬t<k by omega),ite_eq_left (show w<p by omega)] at f
    exact (outNe pq hb (show w<p by omega) f.symm).elim
  · intro t w s v e f
    exact rw2 t w s v e (by change k≤p ∨ (t<p ↔ w<p) at f; omega)
  · intro t w c s v e f
    apply samecol t w c e _ (by omega) (by omega) (by omega)
    change k≤q ∨ (t<p ↔ w<p) at f
    rcases f with l|l
    · have eqc := cw _ _ _ _ e
      unfold z col outer at eqc
      simp only [ite_eq_left l,ite_eq_left s,ite_eq_left v] at eqc
      have i : t-p<b+1 := by omega
      have j : w-p<b+1 := by omega
      have := turnBound i c; have := turnBound j c
      split at eqc <;> split at eqc <;> omega
    exact l
  · intro y h
    obtain ⟨f,u,r⟩ := (hitOcc (a := a) (m := m) miss h eq).1
    exact ⟨f,fun t z => Nat.lt_of_lt_of_le (u t z) ba,r⟩
  intro y h
  obtain ⟨l,e|e⟩ := hitOcc (a := b) (m := n) cold h eq
  · subst y
    refine .inr ⟨l,Nat.lt_succ_self _,by simp [d,i],?_⟩
    intro c e
    let h := if c then 1 else 0
    let t := if e then (if h=0 then b else 0) else h
    have u : t≤b := by unfold t h; split <;> (try split) <;> (try split) <;> omega
    refine ⟨p+t,by dsimp only [d]; omega,?_,?_⟩
    · simp only [d,edgeAt,ite_eq_left (show p≤p+t ∧ p+t<k by omega)]
    have a : turn (b+1) t e=turn q 0 c := by
      have nq : 1≠q := by omega
      unfold t h turn; cases c <;> cases e <;> simp [nq] <;> (try split) <;> omega
    simp only [d,z,col,ite_eq_right (show ¬p+t<p by omega),ite_eq_left (show p+t<k by omega),
      ite_eq_right (show ¬k<p by omega),ite_eq_right (Nat.lt_irrefl k),Nat.add_sub_cancel_left,a]
  exact .inl e
end Two
