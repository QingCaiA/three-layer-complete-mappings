import Reserve

namespace Compact.Steps
open Layers Lift Lift.S
open scoped Classical

variable {G : Type} [Grp G] {P : Nat → Nat → Prop} {a : Nat → Nat}
  {b : Nat → Nat → Nat} {q : Nat → Nat → G} {d : Nat → Nat → Nat → G} {r : Net G}

theorem force (v : Good P a (op P a b q d) r) {m i : Nat} {g : G}
    {f : Nat → Nat} (w : Protect P a r m f) (u : Duty P a i) (o : ¬ Out r i g m) :
    ∃ s, Good P a (op P a b q d) s ∧ Ext r s ∧ Out s i g m ∧ Right s (f i) g m := by
  obtain ⟨n,h⟩ := v.bd
  obtain ⟨l,t,z⟩ := w.1.1 i u n
  let L := mid i (Grp.inv (q l (f i))) l
  have free : ¬ Left r L := by
    rintro ⟨_,_,_,_,_,e⟩
    exact Nat.not_lt_of_ge (h e).2.2.2 t
  have prod : op P a b q d L (mid (f i) g m) = mid i g m := by
    simp [op,L,z,Grp.inv_mul,Grp.one_mul]
  obtain ⟨s,hs,e,x⟩ := insert v (.inl ⟨_,_,rfl⟩) prod o (fun h => o (w.2 i g u h)) free w
    (fun k hk he => .inr ⟨w.1.2 i k u hk he.symm,rfl⟩)
  exact ⟨s,hs,e,⟨_,_,_,x⟩,⟨_,_,_,x⟩⟩

theorem takeOutput (link : Grid.Linked P a b) (cap : Grid.Wide P ∨ Plus P a)
    (v : Good P a (op P a b q d) r) (i : Nat) (g : G) (m : Nat) :
    ∃ s, Good P a (op P a b q d) s ∧ Ext r s ∧ Out s i g m := by
  by_cases o : Out r i g m
  · exact ⟨r,v,fun _ _ _ _ _ _ t => t,o⟩
  obtain ⟨n,h⟩ := v.bd
  obtain ⟨f,w⟩ := v.res m
  have add {L : S G} {j : Nat} {y : G} (pl : Place P i L) (hl : n < height L) (hj : n < j)
      (un : ∀ k, Duty P a k → f k ≠ j) (prod : op P a b q d L (mid j y m) = mid i g m) :
      ∃ s, Good P a (op P a b q d) s ∧ Ext r s ∧ Out s i g m := by
    obtain ⟨s,hs,e,x⟩ := insert v pl prod o
      (fun ⟨_,_,_,e⟩ => Nat.not_lt_of_ge (h e).2.2.1 hj)
      (fun ⟨_,_,_,_,_,e⟩ => Nat.not_lt_of_ge (h e).2.2.2 hl) w
      (fun k u t => (un k u t).elim)
    exact ⟨s,hs,e,_,_,_,x⟩
  by_cases wide : Grid.Wide P
  · obtain ⟨l,j,t,u,p⟩ := wide n
    apply add (L := mid i (g * Grp.inv (q l j)) l) (y := Grp.one)
      (.inl ⟨_,_,rfl⟩) t u (fun _ z => (z.1 wide).elim)
    simp [op,p,Grp.assoc,Grp.inv_mul,Grp.mul_one]
  by_cases mi : Grid.Miss a i
  · obtain ⟨s,hs,e,x,_⟩ := force v w ⟨wide,mi⟩ o
    exact ⟨s,hs,e,x⟩
  obtain ⟨t,rfl⟩ := (Classical.byContradiction mi : ∃ t, a t = i)
  obtain ⟨j,hj,sh,s,rfl⟩ := high wide cap n
  let k := n+1
  let y := Grp.inv (d t k 0 * q (b k 0) (a s)) * g
  apply add (L := top t k 0) (y := y) (.inr ⟨wide,_,_,rfl⟩) (Nat.lt_succ_self n) hj
    (fun i u e => sh (e ▸ w.1.1 i u))
  rw [op,ite_eq_left (link k 0 s)]
  exact congrArg (fun x => mid (a t) x m) (Hori.undo _ _)

theorem takeRight (h : Grid.Support P) (v : Good P a (op P a b q d) r)
    (j : Nat) (y : G) (m : Nat) :
    ∃ s, Good P a (op P a b q d) s ∧ Ext r s ∧ Right s j y m := by
  by_cases o : Right r j y m
  · exact ⟨r,v,fun _ _ _ _ _ _ t => t,o⟩
  obtain ⟨f,w⟩ := v.res m
  by_cases need : ∃ i, Duty P a i ∧ f i = j ∧ ¬ Out r i y m
  · obtain ⟨i,u,rfl,z⟩ := need
    obtain ⟨s,hs,e,_,x⟩ := force v w u z
    exact ⟨s,hs,e,x⟩
  obtain ⟨n,bd⟩ := v.bd
  obtain ⟨l,p⟩ := h.cols j
  let L := mid (n+1) (Grp.one : G) l
  have free : ¬ Left r L := by
    rintro ⟨i,g,t,k,z,e⟩
    rcases (v.ok e).1 with ⟨x,u,r⟩|⟨_,s,u,r⟩
    · have eq : n+1 = i := (mid.inj r).1
      have := (bd e).1
      omega
    · unfold L at r
      cases r
  have prod : op P a b q d L (mid j y m) = mid (n+1) (q l j * y) m := by
    simp [L,op,p,Grp.one_mul]
  obtain ⟨s,hs,e,x⟩ := insert v (.inl ⟨_,_,rfl⟩) prod
    (fun ⟨_,_,_,e⟩ => Nat.not_succ_le_self _ (bd e).1) o free w
    (fun i u t => .inl (Classical.byContradiction fun z => need ⟨i,u,t,z⟩))
  exact ⟨s,hs,e,_,_,_,x⟩

theorem takeLeft (h : Grid.Support P) (cap : Grid.Wide P ∨ Plus P a)
    (v : Good P a (op P a b q d) r) (i : Nat) (x : G) (l : Nat) :
    ∃ s, Good P a (op P a b q d) s ∧ Ext r s ∧ Left s (mid i x l) := by
  by_cases used : Left r (mid i x l)
  · exact ⟨r,v,fun _ _ _ _ _ _ t => t,used⟩
  obtain ⟨n,bd⟩ := v.bd
  obtain ⟨j,p⟩ := h.rows l
  obtain ⟨f,sup,av⟩ := reserve cap j
  have free (k : Nat) (y : G) : ¬ Right r k y (n+1) :=
    fun ⟨_,_,_,e⟩ => Nat.not_succ_le_self _ (bd e).2.1
  have keep : Protect P a r (n+1) f :=
    ⟨sup,fun _ _ _ e => (free _ _ e).elim⟩
  have prod : op P a b q d (mid i x l) (mid j Grp.one (n+1)) = mid i (x * q l j) (n+1) := by
    simp [op,p,Grp.mul_one]
  obtain ⟨s,hs,e,u⟩ := insert v (.inl ⟨_,_,rfl⟩) prod
    (fun ⟨_,_,_,e⟩ => Nat.not_succ_le_self _ (bd e).2.1) (free _ _) used keep
    (fun t u e => (av t u e).elim)
  exact ⟨s,hs,e,_,_,_,_,_,u⟩

end Compact.Steps
