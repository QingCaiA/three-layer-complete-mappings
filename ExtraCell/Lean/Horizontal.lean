import Completion

namespace Lift
open Layers S
open scoped Classical

variable {G : Type} [Grp G] {P : Nat → Nat → Prop} {a : Nat → Nat}
  {b : Nat → Nat → Nat} {q : Nat → Nat → G} {d : Nat → Nat → Nat → G}

namespace Hori

theorem undo (u v : G) : u * (Grp.inv u * v) = v := by
  rw [← Grp.assoc,Grp.mul_inv,Grp.one_mul]

theorem reverseUndo (u v : G) : Grp.inv u * (u * v) = v := by
  rw [← Grp.assoc,Grp.inv_mul,Grp.one_mul]

theorem preimages (a : Nat → Nat) :
    ∃ t : Nat → Nat, ∀ i, ¬ Grid.Miss a i → a (t i) = i := by
  have ex (i : Nat) : ∃ u, ¬ Grid.Miss a i → a u = i := by
    by_cases h : Grid.Miss a i
    · exact ⟨0,fun v => (v h).elim⟩
    obtain ⟨u,e⟩ := (Classical.byContradiction h : ∃ u, a u = i)
    exact ⟨u,fun _ => e⟩
  exact ⟨fun i => (ex i).choose,fun i => (ex i).choose_spec⟩

end Hori

/- For a target (i,g,m), use its normalized coordinate z = αᵢ⁻¹g.
   The routing table is indexed by (z,m). The right entry at j gets
   label αⱼ z. Only when both i and j are hit do we take a top left
   entry. There the rectangular identity transports αⱼ exactly to αᵢ.
   The remaining choices spend separate left rows at fixed i. -/
theorem horizontalPairs (c : Compat P a b q d) (plan : Grid.Plan P a)
    (num : G → Nat) (hn : Function.Injective num) :
    ∃ L R : Requests G, Unique L ∧ LeftShape L ∧ Unique R ∧ RightShape R ∧
      (∀ j y m, Taken R (mid j y m)) ∧
      (∀ i g m, op P a b q d (L i g m) (R i g m) = mid i g m) := by
  obtain ⟨π,w,bij,lab,ok⟩ := plan
  obtain ⟨t,pre⟩ := Hori.preimages a
  let α := fun i => d (t i) 0 0
  let z := fun i g => Grp.inv (α i) * g
  let key := fun i g m => code (num (z i g),m)
  let j := fun i g m => π (key i g m) i
  let l := fun i g m => w i (key i g m)
  let y := fun i g m => α (j i g m) * z i g
  let R : Requests G := fun i g m => mid (j i g m) (y i g m) m
  let L : Requests G := fun i g m =>
    if Grid.Need a i (j i g m)
    then mid i (g * Grp.inv (q (l i g m) (j i g m) * y i g m)) (l i g m)
    else top (t i) (key i g m) 0
  have norm (i g) : α i * z i g = g := Hori.undo _ _
  have same {i g h m n} (e : key i g m = key i h n) : g = h ∧ m = n := by
    have k := codeInjective e
    have k' : z i g = z i h := hn (congrArg Prod.fst k)
    exact ⟨(norm i g).symm.trans ((congrArg (fun x => α i * x) k').trans (norm i h)),
      congrArg Prod.snd k⟩
  refine ⟨L,R,?_,?_,?_,?_,?_,?_⟩
  · intro i g m k h n e
    unfold L at e
    split at e <;> split at e
    · rename_i s u
      obtain ⟨rfl,_,eq⟩ := mid.inj e
      exact ⟨rfl,same (lab _ _ _ s u eq)⟩
    · cases e
    · cases e
    · rename_i s u
      obtain ⟨e1,e2,_⟩ := top.inj e
      have hi := pre i (fun v => s (.inl v))
      have hk := pre k (fun v => u (.inl v))
      have ik := hi.symm.trans ((congrArg a e1).trans hk)
      subst k
      exact ⟨rfl,same e2⟩
  · intro i g m
    unfold L
    split
    · exact .inr ⟨_,_,rfl⟩
    · exact .inl ⟨_,_,rfl⟩
  · intro i g m k h n e
    obtain ⟨ej,ey,rfl⟩ := mid.inj e
    change α (j i g m) * z i g = α (j k h m) * z k h at ey
    rw [ej] at ey
    have ez : z i g = z k h := by
      rw [← Hori.reverseUndo (α (j k h m)) (z i g),ey,Hori.reverseUndo]
    have ek : key i g m = key k h m := by unfold key; rw [ez]
    unfold j at ej
    rw [ek] at ej
    have ik := (bij _).1 ej
    subst k
    exact ⟨rfl,same ek⟩
  · intro i g m
    exact .inr ⟨_,_,rfl⟩
  · intro k u m
    let s := Grp.inv (α k) * u
    obtain ⟨i,e⟩ := (bij (code (num s,m))).2 k
    have ez : z i (α i * s) = s := Hori.reverseUndo _ _
    have ej : j i (α i * s) m = k := by unfold j key; rw [ez,e]
    refine ⟨i,α i * s,m,?_⟩
    unfold R y
    rw [ej,ez]
    exact congrArg (fun v => mid k v m) (Hori.undo _ _)
  · intro i g m
    unfold L R
    split
    · rename_i need
      have p : P (l i g m) (j i g m) := ok i (key i g m) need
      rw [op,ite_eq_left p,Grp.assoc _ (q _ _),Grp.assoc,Grp.inv_mul,Grp.mul_one]
    · rename_i clear
      have hi := pre i (fun v => clear (.inl v))
      have hj := pre (j i g m) (fun v => clear (.inr v))
      have p := c.linked (key i g m) 0 (t (j i g m))
      rw [hj] at p
      have r := c.rect (t i) (key i g m) 0 (t (j i g m)) 0 0
      rw [hj] at r
      unfold y α
      rw [op,ite_eq_left p,hi,← Grp.assoc _ (d _ _ _),r,norm]

theorem horizontalCountable (h : Grid.Support P) (c : Compat P a b q d)
    (cap : Grid.Capacity P a) (num : G → Nat) (hn : Function.Injective num) :
    HasCM (op P a b q d) := by
  obtain ⟨L,R,li,ls,ri,rs,sur,prod⟩ := horizontalPairs c (Grid.makePlan h cap) num hn
  exact complete ⟨num,hn⟩ li ls ri rs sur prod

theorem horizontal [Numbered G] (h : Grid.Support P) (c : Compat P a b q d)
    (cap : Grid.Capacity P a) : HasCM (op P a b q d) :=
  horizontalCountable h c cap tag tagInj

end Lift
