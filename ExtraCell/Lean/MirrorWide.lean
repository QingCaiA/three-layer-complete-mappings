import MirrorChain

namespace Bi.Weave
open Layers Lift Lift.S

variable {G : Type} [Grp G] [Numbered G] {P : Nat → Nat → Prop} {q : Nat → Nat → G} {A : Act G}

theorem wide (h : Grid.Support P) (c : Law P q A) (w : Grid.Wide P) :
    Compact.Tight (prod P q A) := by
  obtain ⟨W,st,_⟩ := stock c 0
  have e : Good (prod P q A) W (fun _ _ _ => False) :=
    ⟨⟨0,fun _ _ _ t => t.elim⟩,fun _ _ _ t => t.elim,fun _ _ _ _ _ t => t.elim,
      fun _ _ _ _ _ t => t.elim,fun _ _ _ _ _ t => t.elim⟩
  apply chain (inv := fun _ => True) st.spare e trivial
  · intro s v u i x l
    by_cases used : L s (mid i x l)
    · exact done v u used
    obtain ⟨j,p⟩ := h.rows l
    obtain ⟨n,f⟩ := fresh v
    let m := n+1
    let z := mid i (x * q l j * Grp.one) m
    have high (a : Nat) (y : G) : n < ht (mid a y m) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_max_right _ _)
    have eq : prod P q A (mid i x l) (mid j Grp.one m) = z := by
      rw [prod,ite_eq_left p]
    exact ⟨_,insert v lm lm ⟨_,_,_,rfl⟩ eq used (f _ (high _ _)).2.1
      (f _ (high _ _)).2.2,trivial,grows,_,_,added⟩
  · intro s v u j y m
    by_cases used : R s (mid j y m)
    · exact done v u used
    obtain ⟨l,p⟩ := h.cols j
    obtain ⟨n,f⟩ := fresh v
    let i := n+1
    let z := mid i (Grp.one * q l j * y) m
    have high (a : Nat) (x : G) : n < ht (mid i x a) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_max_left _ _)
    have eq : prod P q A (mid i Grp.one l) (mid j y m) = z := by
      rw [prod,ite_eq_left p]
    exact ⟨_,insert v lm lm ⟨_,_,_,rfl⟩ eq (f _ (high _ _)).1 used
      (f _ (high _ _)).2.2,trivial,grows,_,_,added⟩
  · intro s v u i g m
    by_cases used : O s (mid i g m)
    · exact done v u used
    obtain ⟨n,f⟩ := fresh v
    obtain ⟨l,j,hl,hj,p⟩ := w n
    let y := Grp.inv (q l j) * g
    have high : n < ht (mid i (Grp.one : G) l) := Nat.lt_of_lt_of_le hl (Nat.le_max_right _ _)
    have large : n < ht (mid j y m) := Nat.lt_of_lt_of_le hj (Nat.le_max_left _ _)
    have eq : prod P q A (mid i Grp.one l) (mid j y m) = mid i g m := by
      unfold y
      rw [prod,ite_eq_left p,Grp.one_mul,← Grp.assoc,Grp.mul_inv,Grp.one_mul]
    exact ⟨_,insert v lm lm ⟨_,_,_,rfl⟩ eq (f _ high).1 (f _ large).2.1 used,
      trivial,grows,_,_,added⟩

end Bi.Weave
