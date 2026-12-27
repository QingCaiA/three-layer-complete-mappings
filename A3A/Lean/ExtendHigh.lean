import Window
import Pool

namespace Bi.Window
open Layers Lift Lift.S
open scoped Classical

variable {G : Type} [Grp G] {n : Nat} {R : Requests G}

namespace High

/- For each high i mark just one target. Every right middle item already
   taken in column i marks its own target. Beyond the previous bound each
   suffix receives infinitely many marks with the unit tag. -/
theorem reserve (thin : ThinR n (strip n) R) (bd : BoundedR (strip n) R) :
    ∃ (u : Nat → G) (d : Nat → Nat),
      (∀ i, n < i → ∀ v m, Covers (strip n) R (mid i v m) → v = u i ∧ m = d i) ∧
      ∀ m t, ∃ i, t < i ∧ n < i ∧ d i = m ∧ u i = Grp.one ∧
        ¬ Covers (strip n) R (mid i Grp.one m) := by
  obtain ⟨b,small⟩ := bd
  let taken := fun i => ∃ z : G × Nat, Covers (strip n) R (mid i z.1 z.2)
  let req := fun p : Nat × Nat => fun i : Nat => n < i ∧ b < i ∧ p.2 < i
  have supply : ∀ p, Unbd id (req p) := by
    intro p t
    exact ⟨n+b+p.2+t+1,show t < n+b+p.2+t+1 by omega,by omega,by omega,by omega⟩
  obtain ⟨f,inj,ok⟩ := allocate code codeInjective req supply
  let value := fun i => if a : taken i then a.choose else
    (Grp.one, if e : ∃ p, f p = i then e.choose.1 else 0)
  refine ⟨fun i => (value i).1,fun i => (value i).2,?_,?_⟩
  · intro i hi v m used
    have a : taken i := ⟨(v,m),used⟩
    have e : value i = a.choose := dite_eq_left a
    change v = (value i).1 ∧ m = (value i).2
    rw [e]
    exact thin i hi v m _ _ used a.choose_spec
  · intro m t
    let i := f (m,t)
    obtain ⟨hi,hb,ht⟩ := ok (m,t)
    have free (v k) (r : Covers (strip n) R (mid i v k)) : False :=
      Nat.not_lt_of_ge (small i v k r) hb
    have fresh : ¬ taken i := fun a => free _ _ a.choose_spec
    have e : ∃ p, f p = i := ⟨(m,t),rfl⟩
    have w : value i = (Grp.one,m) := by
      unfold value
      rw [dite_eq_right fresh,dite_eq_left e,inj (show f e.choose = f (m,t) from e.choose_spec)]
    exact ⟨i,ht,hi,congrArg Prod.snd w,congrArg Prod.fst w,free _ _⟩

variable [Numbered G]

/- A common infinite subset in each slice indexes both the marked targets
   and the remaining right items. Compose the two slice bijections. -/
theorem balance {u : Nat → G} {d : Nat → Nat}
    (fresh : ∀ m t, ∃ i, t < i ∧ n < i ∧ d i = m ∧ u i = Grp.one ∧
      ¬ Covers (strip n) R (mid i Grp.one m)) :
    ∃ (j : Nat → Nat) (y : Nat → G),
      (∀ i, n < i → ¬ Covers (strip n) R (mid (j i) (y i) (d i)) ∧
        (n < j i → y i = u (j i) ∧ d i = d (j i))) ∧
      (∀ i k, n < i → n < k → d i = d k → j i = j k → y i = y k → i = k) ∧
      ∀ m a v, ¬ Covers (strip n) R (mid a v m) → (n < a → v = u a ∧ m = d a) →
        ∃ i, n < i ∧ d i = m ∧ j i = a ∧ y i = v := by
  let C := fun i => n < i ∧ u i = Grp.one ∧ ¬ Covers (strip n) R (mid i Grp.one (d i))
  have many (m t) : ∃ i, t < i ∧ C i ∧ d i = m := by
    obtain ⟨i,gt,h,e,v,a⟩ := fresh m t
    exact ⟨i,gt,⟨h,v,by rw [e]; exact a⟩,e⟩
  let E := fun m i (v : G) => n < i ∧ d i = m ∧ v = Grp.one
  let Y := fun m a v => ¬ Covers (strip n) R (mid a v m) ∧ (n < a → v = u a ∧ m = d a)
  obtain ⟨f,w,ef,ei,es⟩ := fillPool many E (fun _ c => ⟨c.1,rfl,rfl⟩)
  obtain ⟨j,y,yf,yi,ys⟩ := fillPool many Y (fun _ c => ⟨c.2.2,fun _ => ⟨c.2.1.symm,rfl⟩⟩)
  have visit (i) (h : n < i) := es (d i) i Grp.one ⟨h,rfl,rfl⟩
  let p := fun i => if h : n < i then (visit i h).choose else 0
  have inv (i) (h : n < i) : C (p i) ∧ d (p i) = d i ∧ f (p i) = i ∧ w (p i) = Grp.one := by
    unfold p
    rw [dite_eq_left h]
    exact (visit i h).choose_spec
  refine ⟨fun i => j (p i),fun i => y (p i),?_,?_,?_⟩
  · intro i h
    obtain ⟨c,e,_⟩ := inv i h
    have r := yf _ c
    rw [e] at r
    exact r
  · intro i k a b z v t
    obtain ⟨c,e,o,_⟩ := inv i a
    obtain ⟨c',e',o',_⟩ := inv k b
    exact o.symm.trans ((congrArg f (yi _ _ c c' (e.trans (z.trans e'.symm)) v t)).trans o')
  · intro m a v free mark
    obtain ⟨k,c,e,t,z⟩ := ys m a v ⟨free,mark⟩
    obtain ⟨h,o,b⟩ := ef _ c
    obtain ⟨c',e',o',b'⟩ := inv _ h
    have same := ei _ _ c' c (e'.trans o) o' (b'.trans b.symm)
    exact ⟨f k,h,o.trans e,(congrArg j same).trans t,(congrArg y same).trans z⟩

theorem rights (ri : UniqueOn (strip n) R)
    (rs : ∀ i g m, strip n i m → R i g m = Rtop i g m ∨ ∃ j y, R i g m = mid j y m)
    (thin : ThinR n (strip n) R) (bd : BoundedR (strip n) R) :
    ∃ (u : Nat → G) (d j : Nat → Nat) (y : Nat → G) (r : Requests G),
      Unique r ∧ RightShape r ∧ (∀ a v m, Taken r (mid a v m)) ∧
      (∀ i g m, i ≤ n → r i g m = R i g m) ∧
      ∀ i g m, n < i → r i g m =
        if g = u i ∧ m = d i then mid (j i) (y i) m else mid i g m := by
  obtain ⟨u,d,used,fresh⟩ := reserve thin bd
  obtain ⟨j,y,ok,inj,sur⟩ := balance fresh
  let r : Requests G := fun i g m => if i ≤ n then R i g m else
    if g = u i ∧ m = d i then mid (j i) (y i) m else mid i g m
  have lo (i g m) (h : i ≤ n) : r i g m = R i g m := ite_eq_left h
  have hi (i g m) (h : n < i) : r i g m =
      if g = u i ∧ m = d i then mid (j i) (y i) m else mid i g m :=
    ite_eq_right (Nat.not_le_of_gt h)
  have new (i g m) (h : n < i) : ¬ Covers (strip n) R (r i g m) := by
    rw [hi i g m h]
    split
    · rename_i w
      rw [w.2]
      exact (ok i h).1
    · rename_i notMark
      exact fun t => notMark (used i h g m t)
  refine ⟨u,d,j,y,r,?_,?_,?_,lo,hi⟩
  · intro i g m k v b e
    by_cases a : i ≤ n
    · rw [lo i g m a] at e
      by_cases z : k ≤ n
      · rw [lo k v b z] at e
        exact ri a z e
      exact (new k v b (Nat.lt_of_not_ge z) ⟨i,g,m,a,e⟩).elim
    have h := Nat.lt_of_not_ge a
    by_cases z : k ≤ n
    · rw [lo k v b z] at e
      exact (new i g m h ⟨k,v,b,z,e.symm⟩).elim
    have t := Nat.lt_of_not_ge z
    rw [hi i g m h,hi k v b t] at e
    split at e <;> split at e
    · rename_i w w'
      obtain ⟨ej,ey,em⟩ := mid.inj e
      have eq := inj i k h t (w.2.symm.trans (em.trans w'.2)) ej ey
      exact ⟨eq,w.1.trans ((congrArg u eq).trans w'.1.symm),em⟩
    · rename_i w notMark
      obtain ⟨ej,ey,em⟩ := mid.inj e
      obtain ⟨z1,z2⟩ := (ok i h).2 (ej.symm ▸ t)
      exact (notMark ⟨ey.symm.trans (z1.trans (congrArg u ej)),
        em.symm.trans (w.2.trans (z2.trans (congrArg d ej)))⟩).elim
    · rename_i notMark w
      obtain ⟨ej,ey,em⟩ := mid.inj e.symm
      obtain ⟨z1,z2⟩ := (ok k t).2 (ej.symm ▸ h)
      exact (notMark ⟨ey.symm.trans (z1.trans (congrArg u ej)),
        em.symm.trans (w.2.trans (z2.trans (congrArg d ej)))⟩).elim
    · exact mid.inj e
  · intro i g m
    by_cases h : i ≤ n
    · rw [lo i g m h]
      rcases rs i g m h with e|e
      · exact .inl ⟨key i g m,0,0,e⟩
      · exact .inr e
    rw [hi i g m (Nat.lt_of_not_ge h)]
    split <;> exact .inr ⟨_,_,rfl⟩
  · intro a v m
    by_cases c : Covers (strip n) R (mid a v m)
    · obtain ⟨i,g,k,h,e⟩ := c
      exact ⟨i,g,k,(lo i g k h).trans e⟩
    by_cases z : n < a → v = u a ∧ m = d a
    · obtain ⟨i,h,e,w,b⟩ := sur m a v c z
      refine ⟨i,u i,m,?_⟩
      rw [hi i _ _ h,ite_eq_left (show u i = u i ∧ m = d i from ⟨rfl,e.symm⟩),w,b]
    have h : n < a := Classical.byContradiction (fun no => z fun t => (no t).elim)
    refine ⟨a,v,m,?_⟩
    rw [hi a v m h,ite_eq_right (show ¬ (v = u a ∧ m = d a) from fun e => z fun _ => e)]

end High

/- Keep the strip verbatim. Each new first index spends just one middle
   left item, so distinct high indices cannot compete for a left item.
   Every other high target is realized by a top action fixing that column. -/
theorem high [Numbered G] {P : Nat → Nat → Prop} {q : Nat → Nat → G}
    {A : Act G} {L : Requests G} (h : Grid.Support P) (tail : Tail P A n)
    (s : Stage P q A (strip n) L R) (thin : ThinR n (strip n) R)
    (bd : BoundedR (strip n) R) : HasCM (prod P q A) := by
  obtain ⟨u,d,j,y,r,ri,rs,sur,lo,hi⟩ := High.rights s.ri s.rs thin bd
  let l := fun i => (h.cols (j i)).choose
  have p (i) : P (l i) (j i) := (h.cols (j i)).choose_spec
  let x := fun i g => g * Grp.inv (q (l i) (j i) * y i)
  let a : Requests G := fun i g m => if i ≤ n then L i g m else
    if g = u i ∧ m = d i then mid i (x i g) (l i) else Ltop i g m
  have small (i g m) (b : i ≤ n) : a i g m = L i g m := ite_eq_left b
  have large (i g m) (b : n < i) : a i g m =
      if g = u i ∧ m = d i then mid i (x i g) (l i) else Ltop i g m :=
    ite_eq_right (Nat.not_le_of_gt b)
  have shape (i g m) : a i g m = Ltop i g m ∨
      ∃ z t, a i g m = mid i z t ∧ (n < i → g = u i ∧ m = d i) := by
    by_cases b : i ≤ n
    · rw [small i g m b]
      rcases s.ls i g m b with e|⟨z,t,e⟩
      · exact .inl e
      exact .inr ⟨z,t,e,fun ht => (Nat.not_lt_of_ge b ht).elim⟩
    rw [large i g m (Nat.lt_of_not_ge b)]
    split
    · rename_i mark
      exact .inr ⟨_,_,rfl,fun _ => mark⟩
    exact .inl rfl
  have ls : LeftShape a := by
    intro i g m
    rcases shape i g m with e|⟨z,t,e,_⟩
    · exact .inl ⟨0,key i g m,e⟩
    exact .inr ⟨z,t,e⟩
  have li : Unique a := by
    intro i g m k v b e
    rcases shape i g m with w|⟨z,t,w,f⟩ <;>
      rcases shape k v b with w'|⟨z',t',w',f'⟩
    · exact keyInj (top.inj (w.symm.trans (e.trans w'))).2.1
    · cases w.symm.trans (e.trans w')
    · cases w.symm.trans (e.trans w')
    · have eq := (mid.inj (w.symm.trans (e.trans w'))).1
      subst k
      by_cases c : i ≤ n
      · rw [small i _ _ c,small i _ _ c] at e
        exact s.li c c e
      have ht := Nat.lt_of_not_ge c
      exact ⟨rfl,(f ht).1.trans (f' ht).1.symm,(f ht).2.trans (f' ht).2.symm⟩
  have eq (i g m) : prod P q A (a i g m) (r i g m) = mid i g m := by
    by_cases b : i ≤ n
    · rw [small i _ _ b,lo i _ _ b]
      exact s.eq i g m b
    have ht := Nat.lt_of_not_ge b
    rw [large i _ _ ht,hi i _ _ ht]
    split
    · have solve : x i g * q (l i) (j i) * y i = g := by
        unfold x
        rw [Grp.assoc _ (q _ _),Grp.assoc,Grp.inv_mul,Grp.mul_one]
      rw [prod,ite_eq_left (p i),solve]
    · obtain ⟨dom,fixed,one⟩ := tail.left (0,key i g m,0) i ht
      rw [Ltop,prod,ite_eq_left dom,fixed,one,Grp.one_mul]
  obtain ⟨left,bl,ml,tl⟩ := fillLeft ⟨tag,tagInj⟩ li ls
  obtain ⟨right,br,mr,tr,botR⟩ := fillRight ri rs sur
  apply Grid.assemble bl br
  intro z
  cases z with
  | top i m k =>
    obtain ⟨v,w,e⟩ := tl i m k
    obtain ⟨t,b⟩ := tr i m k
    rw [e,b]
    rfl
  | mid i g m => rw [ml,mr,eq]
  | bot i m k =>
    rw [botR]
    cases left (bot i m k) <;> rfl

end Bi.Window
