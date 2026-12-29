import Weave
import MirrorPool

namespace Bi.Weave
open Layers Lift Lift.S
open scoped Classical

variable {G : Type} [Grp G] [Numbered G] {P : Nat → Nat → Prop}
    {q : Nat → Nat → G} {A : Act G} {W : T → Prop} {inv : Net G → Prop} {r : Net G}

/-- Fair scheduling with all three roles required at every middle point.
Neither of the two permutations can leave unused middle arguments. -/
theorem chain (sp : Spare W) (v : Good (prod P q A) W r) (h : inv r)
    (left : ∀ {s}, Good (prod P q A) W s → inv s → ∀ i g m,
      Can (prod P q A) W inv s (fun t => L t (mid i g m)))
    (right : ∀ {s}, Good (prod P q A) W s → inv s → ∀ i g m,
      Can (prod P q A) W inv s (fun t => R t (mid i g m)))
    (out : ∀ {s}, Good (prod P q A) W s → inv s → ∀ i g m,
      Can (prod P q A) W inv s (fun t => O t (mid i g m))) :
    Compact.Tight (prod P q A) := by
  let I := Nat × G × Nat
  let enc := fun a : I => code (a.1,code (tag a.2.1,a.2.2))
  have inj : Function.Injective enc := by
    rintro ⟨i,g,m⟩ ⟨j,y,t⟩ u
    simp only [enc,codeInjective.eq_iff,Prod.mk.injEq,tagInj.eq_iff] at u
    obtain ⟨rfl,rfl,rfl⟩ := u
    rfl
  let dec := fun n : Nat => if z : ∃ a, enc a = n then z.choose else (0,Grp.one,0)
  have decEnc (a : I) : dec (enc a) = a := by
    have k : ∃ t, enc t = enc a := ⟨a,rfl⟩
    unfold dec
    rw [dite_eq_left k]
    exact inj k.choose_spec
  let Sched := {s // Good (prod P q A) W s ∧ inv s}
  let allThree := fun (s : Net G) (a : I) =>
    L s (mid a.1 a.2.1 a.2.2) ∧ R s (mid a.1 a.2.1 a.2.2) ∧ O s (mid a.1 a.2.1 a.2.2)
  have step (a : I) (s : Sched) : ∃ t : Sched, Ext s.val t.val ∧ allThree t.val a := by
    obtain ⟨i,g,m⟩ := a
    obtain ⟨u,vu,hu,eu,x,z,l⟩ := left s.property.1 s.property.2 i g m
    obtain ⟨w,vw,hw,ew,y,k,b⟩ := right vu hu i g m
    obtain ⟨t,vt,ht,et,o⟩ := out vw hw i g m
    exact ⟨⟨t,vt,ht⟩,fun _ _ _ e => et (ew (eu e)),⟨x,z,et (ew l)⟩,⟨y,k,et b⟩,o⟩
  let f : Nat → Sched := Nat.rec ⟨r,v,h⟩ (fun n s => (step (dec n) s).choose)
  have next (n) : Ext (f n).val (f (n+1)).val ∧ allThree (f (n+1)).val (dec n) :=
    (step (dec n) (f n)).choose_spec
  have mono (m n) (u : m ≤ n) : Ext (f m).val (f n).val := by
    induction u with
    | refl => exact fun _ _ _ e => e
    | step _ ih => exact fun _ _ _ e => (next _).1 (ih e)
  have full (i g m) : ∃ n, allThree (f n).val (i,g,m) := by
    have e := (next (enc (i,g,m))).2
    rw [decEnc] at e
    exact ⟨enc (i,g,m) + 1,e⟩
  let E : Net G := fun a b z => ∃ n, (f n).val a b z
  have both {a b z c d w} (u : E a b z) (u' : E c d w) :
      ∃ n, (f n).val a b z ∧ (f n).val c d w := by
    obtain ⟨i,e⟩ := u
    obtain ⟨j,e'⟩ := u'
    exact ⟨max i j,mono _ _ (Nat.le_max_left _ _) e,mono _ _ (Nat.le_max_right _ _) e'⟩
  have ex (i g m) : ∃ p : S G × S G, E p.1 p.2 (mid i g m) := by
    obtain ⟨n,_,_,a,b,e⟩ := full i g m
    exact ⟨(a,b),n,e⟩
  let X := fun i g m => (ex i g m).choose.1
  let Y := fun i g m => (ex i g m).choose.2
  have hit (i g m) : E (X i g m) (Y i g m) (mid i g m) := (ex i g m).choose_spec
  apply tightFinish (l := X) (r := Y) sp
  · intro i g m j y k e
    have t := hit i g m
    rw [e] at t
    obtain ⟨n,a,b⟩ := both t (hit j y k)
    exact mid.inj ((f n).property.1.li a b)
  · intro i g m j y k e
    have t := hit i g m
    rw [e] at t
    obtain ⟨n,a,b⟩ := both t (hit j y k)
    exact mid.inj ((f n).property.1.ri a b)
  · intro i x l
    obtain ⟨n,⟨b,z,e⟩,_⟩ := full i x l
    obtain ⟨j,g,m,rfl⟩ := ((f n).property.1.ok e).2.2.1
    obtain ⟨k,u,t⟩ := both (hit j g m) (show E (mid i x l) b (mid j g m) from ⟨n,e⟩)
    exact ⟨j,g,m,((f k).property.1.oi u t).1⟩
  · intro j y m
    obtain ⟨n,_,⟨a,z,e⟩,_⟩ := full j y m
    obtain ⟨i,g,k,rfl⟩ := ((f n).property.1.ok e).2.2.1
    obtain ⟨d,u,t⟩ := both (hit i g k) (show E a (mid j y m) (mid i g k) from ⟨n,e⟩)
    exact ⟨i,g,k,((f d).property.1.oi u t).2⟩
  · rintro t ⟨i,g,m,e⟩
    obtain ⟨n,u⟩ := hit i g m
    exact ((f n).property.1.ok u).1 t e
  · rintro t ⟨i,g,m,e⟩
    obtain ⟨n,u⟩ := hit i g m
    exact ((f n).property.1.ok u).2.1 t e
  · intro i g m
    obtain ⟨n,u⟩ := hit i g m
    exact ((f n).property.1.ok u).2.2.2

end Bi.Weave
