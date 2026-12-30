import FloorBox

namespace Bi
open Layers Lift Lift.S Window
open scoped Classical
noncomputable section

/- Assign an ordered sequence of intervals. Each choice can use two
   unrelated large numbers, possibly constrained by a sandwich cell. -/
private theorem intervalChoices {X Y : Type} (enc : X → Nat) (ei : Function.Injective enc)
    (size : Y → Nat) (R : X → Nat → Y → Prop)
    (many : ∀ x n, ∃ y, R x n y) (b : Nat) :
    ∃ w : X → Y, ∃ d : X → Nat, (∀ x, b ≤ d x ∧ R x (d x) (w x)) ∧
      ∀ x y, enc x < enc y → size (w x) ≤ d y := by
  have step (k n : Nat) : ∃ r, n ≤ r ∧ ∀ x, enc x = k → ∃ y, R x n y ∧ size y ≤ r := by
    by_cases h : ∃ x, enc x = k
    · obtain ⟨x,rfl⟩ := h
      obtain ⟨y,a⟩ := many x n
      refine ⟨max n (size y),Nat.le_max_left _ _,?_⟩
      intro x' e
      rw [ei e]
      exact ⟨y,a,Nat.le_max_right _ _⟩
    exact ⟨n,Nat.le_refl _,fun x e => (h ⟨x,e⟩).elim⟩
  let D : Nat → Nat := Nat.rec b (fun k n => (step k n).choose)
  have mono {i j} (e : i ≤ j) : D i ≤ D j := by
    induction e with
    | refl => exact Nat.le_refl _
    | @step j _ ih => exact Nat.le_trans ih (step j (D j)).choose_spec.1
  have atX (x) : ∃ y, R x (D (enc x)) y ∧ size y ≤ D (enc x+1) :=
    (step (enc x) (D (enc x))).choose_spec.2 x rfl
  exact ⟨fun x => (atX x).choose,fun x => D (enc x),
    fun x => ⟨mono (Nat.zero_le (enc x)),(atX x).choose_spec.1⟩,
    fun x _ e => Nat.le_trans (atX x).choose_spec.2 (mono e)⟩

private def Shift {Z : Type} (slot : Z → Nat) (keep : Z → Prop) (n : Nat) (old new : Z) :=
  (old = new ∧ keep new) ∨ n < slot new

private theorem intervalDistinct {X Z : Type} {enc : X → Nat} (ei : Function.Injective enc)
    {slot : Z → Nat} {keep : Z → Prop} {f g : X → Z}
    (fi : Function.Injective f) {d : X → Nat} {b : Nat}
    (bd : ∀ x, slot (f x) ≤ b) (lo : ∀ x, b ≤ d x)
    (ok : ∀ x, Shift slot keep (d x) (f x) (g x))
    (inc : ∀ x y, enc x < enc y → slot (g x) ≤ d y) :
    Function.Injective g ∧ ∀ x y, ¬ keep (g x) → ¬ keep (g y) →
      slot (g x) = slot (g y) → x = y := by
  have far (x y) (hx : d x < slot (g x)) (hy : d y < slot (g y))
      (e : slot (g x) = slot (g y)) : x = y := by
    rcases Nat.lt_trichotomy (enc x) (enc y) with h|h|h
    · exact (Nat.not_lt_of_ge (inc x y h) (e.symm ▸ hy)).elim
    · exact ei h
    · exact (Nat.not_lt_of_ge (inc y x h) (e ▸ hx)).elim
  constructor
  · intro x y e
    rcases ok x with ⟨a,_⟩|a <;> rcases ok y with ⟨c,_⟩|c
    · exact fi (a.trans (e.trans c.symm))
    · rw [← e,← a] at c
      exact (Nat.not_lt_of_ge (Nat.le_trans (bd x) (lo y)) c).elim
    · rw [e,← c] at a
      exact (Nat.not_lt_of_ge (Nat.le_trans (bd y) (lo x)) a).elim
    · exact far x y a c (congrArg slot e)
  · intro x y hx hy
    exact far x y ((ok x).resolve_left fun t => hx t.2) ((ok y).resolve_left fun t => hy t.2)

variable {G : Type} {P : Nat → Nat → Prop} {q : Nat → Nat → G} {A : Act G}
  {I J : Nat → Prop}

private def slotL : S G → Nat
  | top i l n => tn (i,l,n)
  | mid _ _ l => l
  | bot .. => 0

private def slotR : S G → Nat
  | top i l n => tn (i,l,n)
  | mid j _ _ => j
  | bot .. => 0

private def keepL (J : Nat → Prop) : S G → Prop
  | mid _ _ l => J l
  | _ => True

private def keepR (I : Nat → Prop) : S G → Prop
  | mid j _ _ => I j
  | _ => True

variable [Grp G]

private theorem renew
    (near : ∀ l j, ¬ J l → P l j → Grid.Deep P j)
    (far : ∀ l j, ¬ I j → P l j → Grid.Rich P l)
    (cl : ∀ i j, I i → ¬ I j → ∀ t, A.dom t j → A.a t j = i → Flex A i)
    (cr : ∀ m l, J m → ¬ J l → ∀ t, A.ran t l → A.b t l = m →
      ∀ n, ∃ k, n < k ∧ ∀ d, ∃ s, d < tn s ∧ A.ran s k ∧ A.b s k = m)
    {i m : Nat} {g : G} {u v : S G} (hi : I i) (hm : J m)
    (e : prod P q A u v = mid i g m) (n : Nat) :
    ∃ z : S G × S G, Shift slotL (keepL J) n u z.1 ∧ Shift slotR (keepR I) n v z.2 ∧
      prod P q A z.1 z.2 = mid i g m := by
  rcases u with ⟨a,b,c⟩|⟨r,x,l⟩|⟨a,b,c⟩ <;>
    rcases v with ⟨s,t,w⟩|⟨j,y,k⟩|⟨s,t,w⟩ <;> try cases e
  · by_cases inside : I j
    · exact ⟨(top a b c,mid j y k),.inl ⟨rfl,trivial⟩,.inl ⟨rfl,inside⟩,e⟩
    have d : A.dom (a,b,c) j := Classical.byContradiction fun h => by simp [prod,h,base] at e
    rw [prod,ite_eq_left d] at e
    obtain ⟨j',big,h⟩ := cl i j hi inside _ d (mid.inj e).1 n
    obtain ⟨⟨s,t,w⟩,large,p,z⟩ := h n
    refine ⟨(top s t w,mid j' (Grp.inv (A.u (s,t,w) j') * g) m),.inr large,.inr big,?_⟩
    simp only [prod,ite_eq_left p,z,← Grp.assoc,Grp.mul_inv,Grp.one_mul]
  · by_cases inside : J l
    · exact ⟨(mid r x l,top s t w),.inl ⟨rfl,inside⟩,.inl ⟨rfl,trivial⟩,e⟩
    have d : A.ran (s,t,w) l := Classical.byContradiction fun h => by simp [prod,h,base] at e
    rw [prod,ite_eq_left d] at e
    obtain ⟨l',big,h⟩ := cr m l hm inside _ d (mid.inj e).2.2 n
    obtain ⟨⟨a,b,c⟩,large,p,z⟩ := h n
    refine ⟨(mid i (g * Grp.inv (A.v (a,b,c) l')) l',top a b c),.inr big,.inr large,?_⟩
    simp only [prod,ite_eq_left p,z,Grp.assoc,Grp.inv_mul,Grp.mul_one]
  · have p : P l j := Classical.byContradiction fun h => by simp [prod,h,base] at e
    have ij := e
    rw [prod,ite_eq_left p] at ij
    obtain ⟨rfl,_,rfl⟩ := mid.inj ij
    by_cases small : J l
    · by_cases inside : I j
      · exact ⟨(mid r x l,mid j y k),.inl ⟨rfl,small⟩,.inl ⟨rfl,inside⟩,e⟩
      obtain ⟨j',large,s⟩ := far l j inside p n
      refine ⟨(mid r x l,mid j' (Grp.inv (x * q l j') * g) k),.inl ⟨rfl,small⟩,.inr large,?_⟩
      simp only [prod,ite_eq_left s,← Grp.assoc (x * q _ _),Grp.mul_inv,Grp.one_mul]
    · obtain ⟨l',big,s⟩ := near l j small p n
      by_cases inside : I j
      · refine ⟨(mid r (g * Grp.inv (q l' j * y)) l',mid j y k),.inr big,.inl ⟨rfl,inside⟩,?_⟩
        simp only [prod,ite_eq_left s,Grp.assoc,Grp.inv_mul,Grp.mul_one]
      obtain ⟨j',large,t⟩ := far l' j inside s n
      refine ⟨(mid r (g * Grp.inv (q l' j' * y)) l',mid j' y k),.inr big,.inr large,?_⟩
      simp only [prod,ite_eq_left t,Grp.assoc,Grp.inv_mul,Grp.mul_one]

def RawBox (P : Nat → Nat → Prop) (q : Nat → Nat → G) (A : Act G) (I J : Nat → Prop) :=
  ∃ L R : Lift.Requests G, Window.UniqueOn (fun i m => I i ∧ J m) L ∧
    Window.UniqueOn (fun i m => I i ∧ J m) R ∧
    ∀ i g m, I i → J m → prod P q A (L i g m) (R i g m) = mid i g m

theorem rawNecessary (I J : Nat → Prop) (cm : Layers.HasCM (prod P q A)) :
    RawBox P q A I J := by
  obtain ⟨f,hf,hp⟩ := cm
  let U := fun i g m => (hp.2 (mid i g m)).choose
  have e (i g m) : prod P q A (U i g m) (f (U i g m)) = mid i g m :=
    (hp.2 (mid i g m)).choose_spec
  have a {i g m j y k} (z : U i g m = U j y k) : i = j ∧ g = y ∧ m = k :=
    mid.inj ((e i g m).symm.trans ((congrArg (fun x => prod P q A x (f x)) z).trans (e j y k)))
  exact ⟨U,fun i g m => f (U i g m),
    fun ⦃_ _ _ _ _ _⦄ _ _ z => a z,fun ⦃_ _ _ _ _ _⦄ _ _ z => a (hf.1 z),
    fun i g m _ _ => e i g m⟩

theorem sparsify [Numbered G] (bi : Bdd I) (bj : Bdd J)
    (near : ∀ l j, ¬ J l → P l j → Grid.Deep P j)
    (far : ∀ l j, ¬ I j → P l j → Grid.Rich P l)
    (cl : ∀ i j, I i → ¬ I j → ∀ t, A.dom t j → A.a t j = i → Flex A i)
    (cr : ∀ m l, J m → ¬ J l → ∀ t, A.ran t l → A.b t l = m →
      ∀ n, ∃ k, n < k ∧ ∀ d, ∃ s, d < tn s ∧ A.ran s k ∧ A.b s k = m)
    (w : RawBox P q A I J) : SparseBox P q A I J := by
  obtain ⟨U,V,ui,vi,eq⟩ := w
  let X := {p : Nat × G × Nat // I p.1 ∧ J p.2.2}
  let enc := fun p : X => key p.val.1 p.val.2.1 p.val.2.2
  have ei : Function.Injective enc := by
    rintro ⟨⟨i,g,m⟩,a⟩ ⟨⟨j,y,k⟩,b⟩ e
    obtain ⟨rfl,rfl,rfl⟩ := keyInj e
    rfl
  let u := fun p : X => U p.val.1 p.val.2.1 p.val.2.2
  let v := fun p : X => V p.val.1 p.val.2.1 p.val.2.2
  have iu : Function.Injective u := by
    rintro ⟨⟨i,g,m⟩,a⟩ ⟨⟨j,y,k⟩,b⟩ e
    obtain ⟨rfl,rfl,rfl⟩ := ui a b e
    rfl
  have iv : Function.Injective v := by
    rintro ⟨⟨i,g,m⟩,a⟩ ⟨⟨j,y,k⟩,b⟩ e
    obtain ⟨rfl,rfl,rfl⟩ := vi a b e
    rfl
  let size := fun z : S G × S G => max (slotL z.1) (slotR z.2)
  obtain ⟨n,bn⟩ := bi
  obtain ⟨m,bm⟩ := bj
  obtain ⟨b,hb⟩ := Count.boundBox (fun i k g => size (U i g k,V i g k)) n m
  have bd (p : X) : size (u p,v p) ≤ b := hb _ _ _ (bn _ p.property.1) (bm _ p.property.2)
  let request := fun (p : X) (d : Nat) (z : S G × S G) =>
    Shift slotL (keepL J) d (u p) z.1 ∧ Shift slotR (keepR I) d (v p) z.2 ∧
      prod P q A z.1 z.2 = mid p.val.1 p.val.2.1 p.val.2.2
  have offer (p : X) (a : Nat) : ∃ z, request p a z :=
    renew near far cl cr p.property.1 p.property.2 (eq _ _ _ p.property.1 p.property.2) a
  obtain ⟨w,d,h,inc⟩ := intervalChoices enc ei size request offer b
  obtain ⟨li,lt⟩ := intervalDistinct ei iu
    (fun p => Nat.le_trans (Nat.le_max_left _ _) (bd p)) (fun p => (h p).1)
    (fun p => (h p).2.1) (fun x y e => Nat.le_trans (Nat.le_max_left _ _) (inc x y e))
  obtain ⟨ri,rt⟩ := intervalDistinct ei iv
    (fun p => Nat.le_trans (Nat.le_max_right _ _) (bd p)) (fun p => (h p).1)
    (fun p => (h p).2.2.1) (fun x y e => Nat.le_trans (Nat.le_max_right _ _) (inc x y e))
  let L : Requests G := fun i g k => if a : I i ∧ J k then (w ⟨(i,g,k),a⟩).1 else base
  let R : Requests G := fun i g k => if a : I i ∧ J k then (w ⟨(i,g,k),a⟩).2 else base
  have l (i g k) (a : I i ∧ J k) : L i g k = (w ⟨(i,g,k),a⟩).1 := dite_eq_left a
  have r (i g k) (a : I i ∧ J k) : R i g k = (w ⟨(i,g,k),a⟩).2 := dite_eq_left a
  refine ⟨L,R,?_,?_,?_,?_,?_⟩
  · intro i g t j y k a z e
    rw [l _ _ _ a,l _ _ _ z] at e
    exact keyInj (congrArg enc (li e))
  · intro i g t j y k a z e
    rw [r _ _ _ a,r _ _ _ z] at e
    exact keyInj (congrArg enc (ri e))
  · intro i g k a z
    rw [l _ _ _ ⟨a,z⟩,r _ _ _ ⟨a,z⟩]
    exact (h _).2.2.2
  · intro t ext i x j y
    rintro ⟨a,g,k,s,e⟩ ⟨u',z,v',f,e'⟩
    rw [l _ _ _ s] at e
    rw [l _ _ _ f] at e'
    have p := lt ⟨(a,g,k),s⟩ ⟨(u',z,v'),f⟩
      (by rw [e]; exact ext) (by rw [e']; exact ext) (by rw [e,e']; rfl)
    rw [p] at e
    have q' := mid.inj (e.symm.trans e')
    exact ⟨q'.1,q'.2.1⟩
  · intro t ext x i y j
    rintro ⟨a,g,k,s,e⟩ ⟨u',z,v',f,e'⟩
    rw [r _ _ _ s] at e
    rw [r _ _ _ f] at e'
    have p := rt ⟨(a,g,k),s⟩ ⟨(u',z,v'),f⟩
      (by rw [e]; exact ext) (by rw [e']; exact ext) (by rw [e,e']; rfl)
    rw [p] at e
    exact (mid.inj (e.symm.trans e')).2

theorem sparseNecessary [Numbered G] (_c : Law P q A) (bi : Bdd I) (bj : Bdd J)
    (near : ∀ l j, ¬ J l → P l j → Grid.Deep P j)
    (far : ∀ l j, ¬ I j → P l j → Grid.Rich P l)
    (cl : ∀ i j, I i → ¬ I j → ∀ t, A.dom t j → A.a t j = i → Flex A i)
    (cr : ∀ m l, J m → ¬ J l → ∀ t, A.ran t l → A.b t l = m →
      ∀ n, ∃ k, n < k ∧ ∀ d, ∃ s, d < tn s ∧ A.ran s k ∧ A.b s k = m)
    (cm : Layers.HasCM (prod P q A)) : SparseBox P q A I J := by
  exact sparsify bi bj near far cl cr (rawNecessary I J cm)

end
end Bi
