import Window

namespace Bi.Window
open Layers Lift Lift.S
open scoped Classical

variable {G : Type} [Grp G] [Numbered G] {P : Nat → Nat → Prop} {q : Nat → Nat → G}
  {A : Act G} {n : Nat}

namespace Low

def leftEnd : S G → Nat
  | mid _ _ l => l
  | _ => 0

def rightFirst : S G → Nat
  | mid j _ _ => j
  | _ => 0

omit [Grp G] in
theorem bounds (n : Nat) (L R : Requests G) :
    ∃ b, n < b ∧ (∀ i x l, Covers (box n) L (mid i x l) → l < b) ∧
      ∀ j y m, Covers (box n) R (mid j y m) → j < b := by
  obtain ⟨d,h⟩ := Count.boundBox
    (fun i m g => max (leftEnd (L i g m)) (rightFirst (R i g m))) n n
  refine ⟨max n d + 1,by omega,?_,?_⟩
  · rintro i x l ⟨a,g,m,⟨u,v⟩,e⟩
    have z := h a m g u v
    rw [e,leftEnd] at z
    omega
  · rintro j y m ⟨a,g,k,⟨u,v⟩,e⟩
    have z := h a k g u v
    rw [e,rightFirst] at z
    omega

/-- Reuse the distinguished pair in every residue class. Its left rows
shift by a full period, leaving the first row of each progression free. -/
theorem periodic {L R : Requests G} (s : Stage P q A (box n) L R) (thin : ThinL n L)
    {b : Nat} (bound : ∀ i x l, Covers (box n) L (mid i x l) → l < b) :
    ∃ e : Nat → Nat × G, (∀ m, (e m).1 ≤ n) ∧ (∀ m, e (m+b) = e m) ∧
      ∀ i g m, n < m → Covers (box n) L (mid i g m) → (i,g) = e m := by
  have pick (l : Nat) : ∃ w : Nat × G, w.1 ≤ n ∧
      ∀ i x, n < l → Covers (box n) L (mid i x l) → (i,x) = w := by
    by_cases z : ∃ i x, Covers (box n) L (mid i x l)
    · obtain ⟨i,x,t⟩ := z
      have small : i ≤ n := by
        obtain ⟨a,g,m,bx,k⟩ := t
        rcases s.ls a g m bx with u|⟨v,r,u⟩
        · cases u.symm.trans k
        · exact (mid.inj (u.symm.trans k)).1 ▸ bx.1
      refine ⟨(i,x),small,?_⟩
      intro j y hl c
      obtain ⟨u,v⟩ := thin l hl j y i x c t
      exact Prod.ext u v
    · exact ⟨(0,Grp.one),Nat.zero_le _,fun i x _ t => (z ⟨i,x,t⟩).elim⟩
  refine ⟨fun m => (pick (m%b)).choose,fun m => (pick _).choose_spec.1,?_,?_⟩
  · intro m
    exact congrArg (fun t => (pick t).choose) (Nat.add_mod_right m b)
  · intro i g m hm c
    exact ((pick m).choose_spec.2 i g hm c).trans
      (congrArg (fun t => (pick t).choose) (Nat.mod_eq_of_lt (bound i g m c)).symm)

omit [Grp G] [Numbered G] in
theorem route {L : Requests G} {b : Nat}
    (bound : ∀ i x l, Covers (box n) L (mid i x l) → l < b)
    {e : Nat → Nat × G} (period : ∀ m, e (m+b) = e m)
    (forced : ∀ i g m, n < m → Covers (box n) L (mid i g m) → (i,g) = e m) :
    ∃ w : Nat → G → Nat → Nat,
      (∀ i g m, w i g m = if (i,g) = e m then m+b else m) ∧
      (∀ i g, Function.Injective (w i g)) ∧
      ∀ i g m, n < m → ¬ Covers (box n) L (mid i g (w i g m)) := by
  refine ⟨fun i g m => if (i,g) = e m then m+b else m,fun _ _ _ => rfl,?_,?_⟩
  · intro i g m k eq
    dsimp only at eq
    split at eq <;> split at eq
    · omega
    · rename_i a d
      exact (d (a.trans ((period m).symm.trans (congrArg e eq)))).elim
    · rename_i d a
      exact (d (a.trans ((period k).symm.trans (congrArg e eq.symm)))).elim
    · exact eq
  · intro i g m hm c
    dsimp only at c
    split at c
    · have := bound _ _ _ c
      omega
    · rename_i d
      exact d (forced i g m hm c)

end Low

theorem low (h : Grid.Support P) (tail : Tail P A n) (cert : Certificate P q A n) :
    ∃ L R, Stage P q A (strip n) L R ∧ ThinR n (strip n) R ∧ BoundedR (strip n) R := by
  obtain ⟨l,r,s,tl,tr⟩ := cert
  obtain ⟨b,nb,bl,br⟩ := Low.bounds n l r
  obtain ⟨e,_,period,forced⟩ := Low.periodic s tl bl
  obtain ⟨w,shift,inj,free⟩ := Low.route bl period forced
  let j := fun m => (h.rows (m+b)).choose
  have edge (m) : P (m+b) (j m) := (h.rows _).choose_spec
  have small (m) : j m ≤ n := (tail.near _ _ (by omega) (edge m)).1
  let y := fun m => Grp.inv (q (m+b) (j m))
  let L : Requests G := fun i g m => if m ≤ n then l i g m else mid i g (w i g m)
  let R : Requests G := fun i g m => if m ≤ n then r i g m else
    if (i,g) = e m then mid (j m) (y m) m else Rtop i g m
  have rs (i g m) (u : strip n i m) :
      R i g m = Rtop i g m ∨ ∃ k z, R i g m = mid k z m := by
    unfold R
    split
    · rename_i hm
      exact s.rs _ _ _ ⟨u,hm⟩
    · split
      · exact .inr ⟨_,_,rfl⟩
      · exact .inl rfl
  have old (k z m) (large : n < k) (c : Covers (strip n) R (mid k z m)) :
      Covers (box n) r (mid k z m) := by
    obtain ⟨i,g,t,u,a⟩ := c
    unfold R at a
    split at a
    · rename_i ht
      exact ⟨i,g,t,⟨u,ht⟩,a⟩
    · split at a
      · exact (Nat.not_lt_of_ge ((mid.inj a).1 ▸ small t) large).elim
      · cases a
  refine ⟨L,R,⟨?_,?_,?_,rs,?_⟩,?_,?_⟩
  · intro i g m k z t u v a
    unfold L at a
    split at a <;> split at a
    · rename_i hm ht
      exact s.li ⟨u,hm⟩ ⟨v,ht⟩ a
    · rename_i hm ht
      exact (free k z t (by omega) ⟨i,g,m,⟨u,hm⟩,a⟩).elim
    · rename_i hm ht
      exact (free i g m (by omega) ⟨k,z,t,⟨v,ht⟩,a.symm⟩).elim
    · obtain ⟨rfl,rfl,d⟩ := mid.inj a
      exact ⟨rfl,rfl,inj _ _ d⟩
  · intro i g m k z t u v a
    rcases rs i g m u with p|⟨x,w',p⟩ <;> rcases rs k z t v with d|⟨x',v',d⟩ <;>
      rw [p,d] at a
    · have c := (top.inj a).1
      exact keyInj (show key i g m = key k z t by omega)
    · cases a
    · cases a
    · obtain ⟨rfl,rfl,rfl⟩ := mid.inj a
      by_cases hm : m ≤ n
      · have q' := p.trans d.symm
        simp only [R,ite_eq_left hm] at q'
        exact s.ri ⟨u,hm⟩ ⟨v,hm⟩ q'
      · simp only [R,ite_eq_right hm] at p d
        split at p
        case isFalse => cases p
        split at d
        case isFalse => cases d
        rename_i a b'
        have eq := a.trans b'.symm
        exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq,rfl⟩
  · intro i g m u
    unfold L
    split
    · rename_i hm
      exact s.ls _ _ _ ⟨u,hm⟩
    · exact .inr ⟨_,_,rfl⟩
  · intro i g m u
    unfold L R
    by_cases hm : m ≤ n
    · rw [ite_eq_left hm,ite_eq_left hm]
      exact s.eq _ _ _ ⟨u,hm⟩
    rw [ite_eq_right hm,ite_eq_right hm,shift]
    by_cases a : (i,g) = e m
    · rw [ite_eq_left a,ite_eq_left a,prod,ite_eq_left (edge m)]
      unfold y
      rw [Grp.assoc,Grp.mul_inv,Grp.mul_one]
    · obtain ⟨d,p,v⟩ := tail.right (2*key i g m,0,0) m (by omega)
      rw [ite_eq_right a,ite_eq_right a,Rtop,prod,ite_eq_left d,p,v,Grp.mul_one]
  · intro k hk z m v t a d
    exact tr k hk z m v t (old _ _ _ hk a) (old _ _ _ hk d)
  · refine ⟨b,?_⟩
    intro k z m c
    by_cases hk : n < k
    · exact Nat.le_of_lt (br _ _ _ (old _ _ _ hk c))
    · omega

end Bi.Window
