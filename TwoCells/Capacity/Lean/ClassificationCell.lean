import Execution
namespace Cell
open Bi Lift Layers
open scoped Classical
variable {G B : Type} [Grp G] [Numbered G] [Numbered B] {A : Act G}
    {P : Nat → Nat → Prop} {Q : Nat → Nat → G}
    {D H X Y : Nat → Prop} {a b r s L J : Nat} {E : Prop} {o : B}

/-- A constructive gain bound. No information about the rest of the support
    or the preimages of the exceptional coordinates is needed here. -/
theorem grant (o : B) (border : Border P D H a b) (c : Law P Q A)
    (dj : ¬ D J) (hl : ¬ H L) (sx : Sz (U A D) r) (sy : Sz (V A H) s)
    {k : Nat} (ok : r*s ≤ a*b+k) (kp : k≤a+r) (kq : k≤b+s)
    (ku : EndHit A L → k≤a) (kv : Hit A J → k≤b) (yes : k ≠ 0 → P L J) :
    HasCM (Floor.mul o P Q A) := by
  let X := fun i => D i ∨ U A D i
  let Y := fun m => H m ∨ V A H m
  have bx : Sz X (a+r) := border.sd.join sx (fun _ u v => v.1 u)
  have by' : Sz Y (b+s) := border.sh.join sy (fun _ u v => v.1 u)
  have ix (i) (u : ¬ X i) : Hit A i :=
    Classical.byContradiction fun h => u (.inr ⟨fun d => u (.inl d),h⟩)
  have my (m) (u : ¬ Y m) : EndHit A m :=
    Classical.byContradiction fun h => u (.inr ⟨fun d => u (.inl d),h⟩)
  have holes : ¬ Holes A := by
    obtain ⟨n,h⟩ := bx.bound
    intro no
    obtain ⟨i,g,w⟩ := no n
    exact w (ix _ fun t => Nat.not_le_of_gt g (h i t))
  have gaps : ¬ Gaps A := by
    obtain ⟨n,h⟩ := by'.bound
    intro no
    obtain ⟨i,g,w⟩ := no n
    exact endIff.mp (my _ fun t => Nat.not_le_of_gt g (h i t)) w
  obtain ⟨I,K,f,_⟩ := frames border.support c border.nw holes gaps 0
  rw [Floor.bridge,windowIff border.support c border.nw f]
  let j := r*s - a*b
  have le : j ≤ k := by unfold j; omega
  have two : j ≠ 0 → 2 ≤ b+s := by
    intro u
    have := border.hb
    by_cases h : s=0
    · simp [j,h] at u
    omega
  obtain ⟨Z,l,t,z⟩ := packing bx by' (Nat.le_trans le kp) (Nat.le_trans le kq) two (Q L J)
  have hall := centerHall bx by' border.sd border.sh z.size z.inside
    ⟨⟨l,z.left⟩,t,z.right⟩ (arith.mpr (by unfold j; omega))
  have bill := repairs border.sd border.sh z (L := L) (J := J)
    (fun h => Nat.le_trans le (ku (my _ h))) (fun h => Nat.le_trans le (kv (ix _ h))) hall
  refine realizeBoard border c (fun _ => Or.inl) (fun _ => Or.inl) ix my dj hl z
    (fun _ t => yes ?_) bill f.cs.1 f.bj
  have pos := z.size.pos t
  intro eq
  have jz : j=0 := by omega
  simp [jz] at pos

theorem finiteSuccess (o : B) (t : Shape P D H L J E) (d : Sz D a) (h : Sz H b)
    (da : 0<a) (hb : 0<b) (c : Law P Q A) (sync : E → (Hit A J ↔ EndHit A L))
    (sx : Sz (U A D) r) (sy : Sz (V A H) s)
    (ok : r*s ≤ a*b + bonus E (Hit A J) a b (a+r) (b+s)) :
    HasCM (Floor.mul o P Q A) := by
  apply grant o (t.border d h da hb) c t.col t.row sx sy ok
  · unfold bonus; split <;> first | omega | split <;> omega
  · unfold bonus; split <;> first | omega | split <;> omega
  · intro v
    by_cases e : E
    · simp only [bonus,ite_eq_left e,ite_eq_left ((sync e).mpr v)]; omega
    simp [bonus,e]
  · intro u
    simp only [bonus,ite_eq_left u]; split <;> omega
  intro k
  by_cases e : E
  · exact (t.eq _ _).mpr (.inr (.inr ⟨e,rfl,rfl⟩))
  simp [bonus,e] at k

theorem finiteCell (o : B) (t : Shape P D H L J E) (d : Sz D a) (h : Sz H b)
    (da : 0<a) (hb : 0<b) (c : Law P Q A) (sync : E → (Hit A J ↔ EndHit A L))
    (sx : Sz (U A D) r) (sy : Sz (V A H) s) :
    HasCM (Floor.mul o P Q A) ↔ r*s ≤ a*b + bonus E (Hit A J) a b (a+r) (b+s) := by
  have ml : Many A := by
    obtain ⟨i,u⟩ := sx.bound
    obtain ⟨j,v⟩ := d.bound
    intro n
    refine ⟨n+i+j+1,by omega,Classical.byContradiction fun w => ?_⟩
    have := u _ ⟨fun k => by have := v _ k; omega,w⟩
    omega
  have mr : ManyR A := by
    obtain ⟨i,u⟩ := sy.bound
    obtain ⟨j,v⟩ := h.bound
    intro n
    have e : EndHit A (n+i+j+1) := by
      apply Classical.byContradiction
      intro w
      have := u _ ⟨fun k => by have := v _ k; omega,w⟩
      omega
    obtain ⟨w,l,k,p⟩ := e
    exact ⟨w,l,by omega,k⟩
  exact ⟨fun cm => necessary t d h c ml mr sync cm _ _ _ _ sx sy (fun _ => id) (fun _ => id),
    finiteSuccess o t d h da hb c sync sx sy⟩

theorem noMissLeft (o : B) (bdr : Border P D H a b) (c : Law P Q A)
    (mr : ManyR A) (u : ∀ i, ¬ U A D i) : HasCM (Floor.mul o P Q A) := by
  apply (Floor.bridge o).mpr
  apply withoutGaps bdr.support c bdr.nw _ (.inl mr)
  intro X _
  refine ⟨id,fun i h => ?_,fun _ _ _ _ e => e⟩
  by_cases z : D i
  · exact .inl fun n => ⟨n+1,Nat.lt_succ_self _,bdr.right _ _ z⟩
  exact .inr ⟨i,h,selfReach c (Classical.byContradiction fun t => u i ⟨z,t⟩)⟩

theorem noMissRight (o : B) (bdr : Border P D H a b) (c : Law P Q A)
    (ml : Many A) (v : ∀ m, ¬ V A H m) : HasCM (Floor.mul o P Q A) := by
  obtain ⟨C⟩ := Compact.Transpose.pairing
  have b' : Border (Compact.Transpose.flip P) H D b a :=
    ⟨bdr.sh,bdr.sd,bdr.hb,bdr.da,fun _ _ => bdr.right _ _,fun _ _ => bdr.left _ _,
      fun z => bdr.nw (Mirror.wide.mp z)⟩
  apply (Mirror.finiteCM C o o).mpr
  apply noMissLeft o b' (Mirror.law C c)
  · intro n
    obtain ⟨i,k,t,j,d,rfl⟩ := ml n
    refine ⟨Mirror.swapT C t,j,?_⟩
    simp only [Mirror.act,Mirror.swapSwap]; exact ⟨k,d⟩
  rintro i ⟨w,z⟩
  exact v i ⟨w,fun t => z ((Mirror.hit C _).mpr (endIff.mp t))⟩

theorem unboundedSizes {X : Nat → Prop} (u : ¬ Bdd X) (n : Nat) :
    ∃ Y : Nat → Prop, Sz Y n ∧ ∀ i, Y i → X i := by
  induction n with
  | zero => exact ⟨_,Sz.empty,fun _ h => h.elim⟩
  | succ n ih =>
    obtain ⟨Y,s,t⟩ := ih
    obtain ⟨b,k⟩ := s.bound
    have e : ∃ i, X i ∧ ¬ Y i := Classical.byContradiction fun w =>
      u ⟨b,fun i z => k i (Classical.byContradiction fun v => w ⟨i,z,v⟩)⟩
    obtain ⟨i,z,v⟩ := e
    exact ⟨_,s.extra i v,fun j h => h.elim (t j) fun e => e.symm ▸ z⟩

theorem classification (o : B) (t : Shape P D H L J E) (d : Sz D a) (h : Sz H b)
    (da : 0<a) (hb : 0<b) (c : Law P Q A) (ml : Many A) (mr : ManyR A)
    (sync : E → (Hit A J ↔ EndHit A L)) :
    HasCM (Floor.mul o P Q A) ↔ Test A D H J E a b := by
  refine ⟨necessary t d h c ml mr sync,fun test => ?_⟩
  by_cases u : Bdd (U A D)
  · by_cases v : Bdd (V A H)
    · obtain ⟨r,x⟩ := sizeNat u
      obtain ⟨s,y⟩ := sizeNat v
      exact finiteSuccess o t d h da hb c sync x y (test _ _ _ _ x y (fun _ => id) (fun _ => id))
    apply noMissLeft o (t.border d h da hb) c mr
    intro i w
    obtain ⟨Y,y,q⟩ := unboundedSizes v (a*b+a+2)
    have z := test (fun j => j=i) Y 1 _ ⟨[i],by simp,by simp,rfl⟩ y
      (by rintro _ rfl; exact w) q
    rw [Nat.one_mul] at z
    unfold bonus at z
    split at z <;> first | omega | split at z <;> omega
  apply noMissRight o (t.border d h da hb) c ml
  intro i w
  obtain ⟨X,x,p⟩ := unboundedSizes u (a*b+b+2)
  have z := test X (fun j => j=i) _ 1 x ⟨[i],by simp,by simp,rfl⟩ p
    (by rintro _ rfl; exact w)
  rw [Nat.mul_one] at z
  unfold bonus at z
  split at z <;> first | omega | split at z <;> omega
end Cell
