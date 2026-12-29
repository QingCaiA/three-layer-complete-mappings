import Design

namespace Bi
open Layers Lift Lift.S
open scoped Classical

variable {G : Type} [Grp G] {P : Nat → Nat → Prop} {q : Nat → Nat → G} {A : Act G}

private theorem undo (u v : G) : u * (Grp.inv u * v) = v := by
  rw [← Grp.assoc,Grp.mul_inv,Grp.one_mul]

private theorem reverseUndo (u v : G) : Grp.inv u * (u * v) = v := by
  rw [← Grp.assoc,Grp.inv_mul,Grp.one_mul]

/-- Separate requests for top left factors from an unbounded reserve
in every top row. The latter is needed to fill the top products. -/
private theorem arrange {π : Nat → Nat → Nat} {a b : Nat → G} {use : Nat → Nat → Prop}
    (off : ∀ i k, ¬ use i k → ∃ w, Plenty A i (π k i) w ∧ w * b (π k i) = a i) :
    ∃ t : T → T, Function.Injective t ∧
      (∀ i k, ¬ use i k → A.dom (t (0,i,k)) (π k i) ∧
        A.a (t (0,i,k)) (π k i) = i ∧ A.u (t (0,i,k)) (π k i) * b (π k i) = a i) ∧
      ∀ i n, (t (1,i,n)).1 = i ∧ n < tn (t (1,i,n)) := by
  let R : T → T → Prop := fun p t =>
    if p.1 = 0 then
      (¬ use p.2.1 p.2.2 → A.dom t (π p.2.2 p.2.1) ∧
        A.a t (π p.2.2 p.2.1) = p.2.1 ∧ A.u t (π p.2.2 p.2.1) * b (π p.2.2 p.2.1) = a p.2.1)
    else t.1 = p.2.1 ∧ p.2.2 < tn t
  have many (p : T) : Unbd tn (R p) := by
    obtain ⟨s,i,k⟩ := p
    intro n
    by_cases z : s = 0
    · by_cases w : use i k
      · exact ⟨(0,n+1,0),codeBig _ _,by simp [R,z,w]⟩
      obtain ⟨v,h,e⟩ := off i k w
      obtain ⟨t,u,d,f,g⟩ := h n
      exact ⟨t,u,by simpa only [R,z,ite_true] using
        (fun _ : ¬ use i k => And.intro d (And.intro f ((congrArg (fun x => x * b (π k i)) g).trans e)))⟩
    · let t : T := (i,max k n + 1,0)
      have bnd : max k n < tn t := codeBig _ _
      refine ⟨t,Nat.lt_of_le_of_lt (Nat.le_max_right _ _) bnd,?_⟩
      simp only [R,z,ite_false]
      exact ⟨rfl,Nat.lt_of_le_of_lt (Nat.le_max_left _ _) bnd⟩
  obtain ⟨t,inj,rule⟩ := allocate tn tnInj R many
  exact ⟨t,inj,fun i k => by simpa [R] using rule (0,i,k),
    fun i n => by simpa [R] using rule (1,i,n)⟩



/-- The two normalizations may differ. For each output (i,g,m) use the
table indexed by (a(i)⁻¹ g,m), then multiply its label on the left by b(j).
All right middle elements are used once. -/
theorem realizeCountable (plan : Design P A) (num : G → Nat) (hn : Function.Injective num) :
    HasCM (prod P q A) := by
  obtain ⟨π,w,a,b,use,bij,ok,lab,off⟩ := plan
  obtain ⟨t,inj,act,extra⟩ := arrange off
  let z := fun i g => Grp.inv (a i) * g
  let key := fun i g m => code (num (z i g),m)
  let j := fun i g m => π (key i g m) i
  let l := fun i g m => w i (key i g m)
  let y := fun i g m => b (j i g m) * z i g
  let R : Requests G := fun i g m => mid (j i g m) (y i g m) m
  let L : Requests G := fun i g m =>
    if use i (key i g m)
    then mid i (g * Grp.inv (q (l i g m) (j i g m) * y i g m)) (l i g m)
    else useTop (t (0,i,key i g m))
  have norm (i g) : a i * z i g = g := undo _ _
  have same {i g h m n} (e : key i g m = key i h n) : g = h ∧ m = n := by
    have k := codeInjective e
    have k' : z i g = z i h := hn (congrArg Prod.fst k)
    exact ⟨(norm i g).symm.trans ((congrArg (fun x => a i * x) k').trans (norm i h)),
      congrArg Prod.snd k⟩
  refine finish (l := L) (r := R) ⟨num,hn⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i g m k h n e
    unfold L at e
    split at e <;> split at e
    · rename_i s u
      obtain ⟨rfl,_,eq⟩ := mid.inj e
      exact ⟨rfl,same (lab _ _ _ s u eq)⟩
    · cases e
    · cases e
    · have p := inj (useTopInj e)
      obtain ⟨rfl,eq⟩ := Prod.mk.inj (Prod.mk.inj p).2
      exact ⟨rfl,same eq⟩
  · intro i g m
    unfold L
    split
    · exact .inr ⟨_,_,rfl⟩
    · exact .inl ⟨_,rfl⟩
  · intro i n
    refine ⟨t (1,i,n),(extra i n).2,(extra i n).1,?_⟩
    rintro ⟨k,g,m,e⟩
    unfold L at e
    split at e
    · cases e
    · cases (Prod.mk.inj (inj (useTopInj e))).1
  · intro i g m k h n e
    obtain ⟨ej,ey,rfl⟩ := mid.inj e
    change b (j i g m) * z i g = b (j k h m) * z k h at ey
    rw [ej] at ey
    have ez : z i g = z k h := by
      rw [← reverseUndo (b (j k h m)) (z i g),ey,reverseUndo]
    have ek : key i g m = key k h m := by unfold key; rw [ez]
    unfold j at ej
    rw [ek] at ej
    have ik := (bij _).1 ej
    subst k
    exact ⟨rfl,same ek⟩
  · intro i g m
    exact .inr ⟨_,_,rfl⟩
  · intro k u m
    let s := Grp.inv (b k) * u
    obtain ⟨i,e⟩ := (bij (code (num s,m))).2 k
    have ez : z i (a i * s) = s := reverseUndo _ _
    have ej : j i (a i * s) m = k := by unfold j key; rw [ez,e]
    refine ⟨i,a i * s,m,?_⟩
    unfold R y
    rw [ej,ez]
    exact congrArg (fun v => mid k v m) (undo _ _)
  · intro i g m
    unfold L R
    split
    · rename_i need
      have p : P (l i g m) (j i g m) := ok i (key i g m) need
      rw [prod,ite_eq_left p,Grp.assoc _ (q _ _),Grp.assoc,Grp.inv_mul,Grp.mul_one]
    · rename_i clear
      obtain ⟨d,x,r⟩ := act i (key i g m) clear
      unfold useTop y j
      rw [prod,ite_eq_left d,x,← Grp.assoc,r,norm]

theorem realize [Numbered G] (plan : Design P A) : HasCM (prod P q A) :=
  realizeCountable plan tag tagInj

end Bi
