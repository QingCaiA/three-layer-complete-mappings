import Sizes
namespace Cell
open Lift
open scoped Classical

variable {U V : Type} {X : U → Prop} {Y : V → Prop} {p q : Nat}

theorem Sz.select [Inhabited V] (a : Sz X p) (b : Sz Y q)
    {R : U → V → Prop} (ok : ∀ u, X u → ∃ v, Y v ∧ R u v)
    (single : ∀ u w v, X u → X w → R u v → R w v → u=w) : p ≤ q := by
  let f := fun u => if h : X u then (ok u h).choose else default
  have s (u) (h : X u) : Y (f u) ∧ R u (f u) := by
    simp only [f,dite_eq_left h]
    exact (ok u h).choose_spec
  refine a.compare b (f := f) ⟨fun u h => (s u h).1,?_⟩
  intro u w h k e
  exact single u w _ h k (e ▸ (s u h).2 : R u (f w)) (s w k).2

theorem vacant [Inhabited U] [Inhabited V] (a : Sz X p) (b : Sz Y q) (lt : p < q)
    (f : U → V) : ∃ v, Y v ∧ ¬ img X f v := by
  apply Classical.byContradiction
  intro bad
  have find (v) (h : Y v) : img X f v := Classical.byContradiction fun no => bad ⟨v,h,no⟩
  exact Nat.not_le_of_gt lt (b.select a (R := fun v u => f u = v) find
    fun _ _ _ _ _ e d => e.symm.trans d)

variable {G : Type} [Grp G]
abbrev Pick (G : Type) := G × G × Bool

def symbol (u : Pick G) := u.1 * u.2.1
def Diag (X : Pick G → Prop) := MonoOn X Prod.fst ∧
  MonoOn X (fun t => t.2.1) ∧ MonoOn X (fun t => (symbol t,t.2.2))

def OpenSlot (X : Pick G → Prop) (v : G) (c : Bool) :=
  ∀ u, X u → symbol u = v → u.2.2 ≠ c

theorem lc {x y z : G} (h : x*y = x*z) : y=z := by
  have e := congrArg (fun u => Grp.inv x * u) h
  simpa only [← Grp.assoc,Grp.inv_mul,Grp.one_mul] using e

theorem rc {x y z : G} (h : y*x = z*x) : y=z := by
  have e := congrArg (fun u => u * Grp.inv x) h
  simpa only [Grp.assoc,Grp.mul_inv,Grp.mul_one] using e

theorem putPick {X : Pick G → Prop} {n : Nat} (s : Sz X n) (d : Diag X) (x y : G)
    (u : ¬ img X Prod.fst x) (w : ¬ img X (fun t => t.2.1) y) (c : Bool)
    (z : OpenSlot X (x*y) c) :
    Sz (fun i => X i ∨ i=(x,y,c)) (n+1) ∧ Diag (fun i => X i ∨ i=(x,y,c)) := by
  refine ⟨s.extra _ (fun h => u ⟨_,h,rfl⟩),?_,?_,?_⟩
  · rintro a b (h|rfl) (k|rfl) e
    · exact d.1 a b h k e
    · exact (u ⟨a,h,e⟩).elim
    · exact (u ⟨b,k,e.symm⟩).elim
    rfl
  · rintro a b (h|rfl) (k|rfl) e
    · exact d.2.1 a b h k e
    · exact (w ⟨a,h,e⟩).elim
    · exact (w ⟨b,k,e.symm⟩).elim
    rfl
  rintro a b (h|rfl) (k|rfl) e
  · exact d.2.2 a b h k e
  · exact (z a h (Prod.mk.inj e).1 (Prod.mk.inj e).2).elim
  · exact (z b k (Prod.mk.inj e.symm).1 (Prod.mk.inj e.symm).2).elim
  rfl

variable [Numbered G]

/-- An absent symbol gives either a direct placement or a one-entry exchange.
    Otherwise every absent symbol would give a distinct doubled symbol. -/
theorem exchangeSlot {X : Pick G → Prop} {n : Nat} (s : Sz X n) (d : Diag X)
    (lt : n < Numbered.size G) (x y : G) :
    ∃ b, ¬ img X symbol (x*b) ∧
      (¬ img X (fun t => t.2.1) b ∨ ∃ u, X u ∧ u.2.1=b ∧ ∃ c, OpenSlot X (u.1*y) c) := by
  letI : Inhabited G := ⟨Grp.one⟩
  let R := img X symbol
  let F := fun z => ¬ R z
  obtain ⟨r,m,a,b,h⟩ := (labels G).part R
  have sr : Sz R r := a.rel fun _ => and_iff_right trivial
  have sm : Sz F m := b.rel fun _ => and_iff_right trivial
  apply Classical.byContradiction
  intro bad
  have choice (z : G) (t : F z) :
      ∃ u, X u ∧ x*u.2.1=z ∧ ∀ c, ∃ v, X v ∧ symbol v = u.1*y ∧ v.2.2=c := by
    let k := Grp.inv x * z
    have e : x*k=z := by rw [show k = _ from rfl,← Grp.assoc,Grp.mul_inv,Grp.one_mul]
    have miss : ¬ img X symbol (x*k) := by rw [e]; exact t
    have mem : img X (fun t => t.2.1) k :=
      Classical.byContradiction fun no => bad ⟨k,miss,.inl no⟩
    obtain ⟨u,w,rfl'⟩ := mem
    change u.2.1=k at rfl'
    refine ⟨u,w,by rw [rfl',e],fun c => ?_⟩
    apply Classical.byContradiction
    intro no
    exact bad ⟨k,miss,.inr ⟨u,w,rfl',c,fun v hv eq f => no ⟨v,hv,eq,f⟩⟩⟩
  let f := fun z => if t : F z then (choice z t).choose else default
  have info (z) (t : F z) : X (f z) ∧ x*(f z).2.1=z ∧
      ∀ c, ∃ v, X v ∧ symbol v = (f z).1*y ∧ v.2.2=c := by
    simp only [f,dite_eq_left t]
    exact (choice z t).choose_spec
  let W := fun u : Pick G => u.2.2 = true
  obtain ⟨i,j,si,sj,hij⟩ := s.part W
  let D := fun z => ∃ u, X u ∧ W u ∧ symbol u=z
  obtain ⟨e,l,se,sl,hel⟩ := sr.part D
  have ei : e ≤ i := by
    apply se.select si (R := fun z u => symbol u=z) _ (fun _ _ _ _ _ p q => p.symm.trans q)
    rintro z ⟨_,u,w,g,t⟩
    exact ⟨u,⟨w,g⟩,t⟩
  have lj : l+m ≤ j := by
    have sz := sl.join sm (fun z u v => v u.1)
    let Q := fun z => if F z then (f z).1*y else z
    apply sz.select sj (R := fun z u => symbol u=Q z)
    · rintro z (⟨⟨u,w,g⟩,no⟩|t)
      · exact ⟨u,⟨w,fun k => no ⟨u,w,k,g⟩⟩,by rw [g]; exact (ite_eq_right (show ¬ F z from
          fun a => a ⟨u,w,g⟩)).symm⟩
      obtain ⟨v,w,g,k⟩ := (info z t).2.2 false
      exact ⟨v,⟨w,by simp [W,k]⟩,g.trans (ite_eq_left t).symm⟩
    intro z z' v hz hz' g g'
    have eq := g.symm.trans g'
    have has (t) (u : F t) : D (Q t) := by
      obtain ⟨w,p,k,r⟩ := (info t u).2.2 true
      exact ⟨w,p,r,k.trans (ite_eq_left u).symm⟩
    have fix (t) (u : R t ∧ ¬ D t) : Q t=t := ite_eq_right (fun s => s u.1)
    rcases hz with p|p <;> rcases hz' with q|q
    · rwa [fix _ p,fix _ q] at eq
    · exact (p.2 (by rw [← fix _ p,eq]; exact has _ q)).elim
    · exact (q.2 (by rw [← fix _ q,← eq]; exact has _ p)).elim
    simp only [Q,ite_eq_left p,ite_eq_left q] at eq
    have u := info _ p
    have w := info _ q
    have same := d.1 _ _ u.1 w.1 (rc eq)
    rw [← u.2.1,same,w.2.1]
  omega

theorem weakDiagonal (G : Type) [Grp G] [Numbered G] :
    ∃ y : G → G, ∃ c : G → Bool, Function.Injective y ∧
      Function.Injective (fun x => (x*y x,c x)) := by
  letI : Inhabited G := ⟨Grp.one⟩
  have grow (n) (h : n ≤ Numbered.size G) : ∃ X : Pick G → Prop, Sz X n ∧ Diag X := by
    induction n with
    | zero => exact ⟨_,Sz.empty,fun _ _ e => e.elim,fun _ _ e => e.elim,fun _ _ e => e.elim⟩
    | succ n ih =>
      obtain ⟨X,s,d⟩ := ih (by omega)
      obtain ⟨x,_,u⟩ := vacant s (labels G) h Prod.fst
      obtain ⟨y,_,v⟩ := vacant s (labels G) h (fun t => t.2.1)
      obtain ⟨b,miss,e⟩ := exchangeSlot s d h x y
      rcases e with free|⟨a,w,rfl,c,z⟩
      · exact ⟨_,putPick s d x b u free false (fun t m p _ => miss ⟨t,m,p⟩)⟩
      have pos := s.pos w
      let Y := fun i => X i ∧ i≠a
      have sy : Sz Y (n-1) := s.rest (X' := fun i => i=a) ⟨[a],by simp,by simp,rfl⟩
        (by rintro _ rfl; exact w)
      have dy : Diag Y := ⟨fun i j p q => d.1 i j p.1 q.1,
        fun i j p q => d.2.1 i j p.1 q.1,fun i j p q => d.2.2 i j p.1 q.1⟩
      have fresh : ¬ img Y Prod.fst a.1 := by
        rintro ⟨t,g,r⟩; exact g.2 (d.1 t a g.1 w r)
      obtain ⟨s',d'⟩ := putPick sy dy a.1 y fresh
        (by rintro ⟨t,g,r⟩; exact v ⟨t,g.1,r⟩) c (fun t g => z t g.1)
      rw [show n-1+1=n by omega] at s'
      refine ⟨_,putPick s' d' x a.2.1 ?_ ?_ (!c) ?_⟩
      · rintro ⟨t,g|rfl,r⟩
        · exact u ⟨t,g.1,r⟩
        exact u ⟨a,w,r⟩
      · rintro ⟨t,g|rfl,r⟩
        · exact g.2 (d.2.1 _ _ g.1 w r)
        exact v ⟨a,w,r.symm⟩
      rintro t (g|rfl) r
      · exact (miss ⟨t,g.1,r⟩).elim
      simp
  obtain ⟨X,s,d⟩ := grow _ (Nat.le_refl _)
  have sur (x : G) : img X Prod.fst x := by
    apply Classical.byContradiction
    intro bad
    have h := ((s.map d.1).extra x bad).sub (labels G) (fun _ _ => trivial)
    omega
  let f := fun x => (sur x).choose
  have m (x) : X (f x) := (sur x).choose_spec.1
  have e (x) : (f x).1=x := (sur x).choose_spec.2
  refine ⟨fun x => (f x).2.1,fun x => (f x).2.2,?_,?_⟩
  · intro x y k
    exact (e x).symm.trans ((congrArg Prod.fst (d.2.1 _ _ (m x) (m y) k)).trans (e y))
  intro x y k
  have eq : (symbol (f x),(f x).2.2) = (symbol (f y),(f y).2.2) := by
    simp only [symbol,e]; exact k
  exact (e x).symm.trans ((congrArg Prod.fst (d.2.2 _ _ (m x) (m y) eq)).trans (e y))
end Cell
