import TightClassification
import Bridge
import Sparse

/- Vary just the nonzero inner projection, preserving the whole middle.
An extra supported value is required on either side. -/
namespace Compact.Flip
open Layers
open Lift (Grp Numbered Compat SameData GoodCol canonical flatOfSingleton compatIff)
open scoped Classical

variable {G B : Type} [Grp G] {P : Nat → Nat → Prop} (o : B)

def GoodRow (P : Nat → Nat → Prop) : Prop := GoodCol (Transpose.flip P)

def Possible (P : Nat → Nat → Prop) (q : Nat → Nat → G) : Prop :=
  ∃ a b d, Compat P a b q d ∧ HasCM (mul o P a b q d)

def Universal (P : Nat → Nat → Prop) (q : Nat → Nat → G) : Prop :=
  ∀ a b d, Compat P a b q d → HasCM (mul o P a b q d)

def Switchable (P : Nat → Nat → Prop) (q : Nat → Nat → G) : Prop :=
  ∃ a b d a' b' d', Compat P a b q d ∧ Compat P a' b' q d' ∧
    SameData (mul o P a b q d) (mul o P a' b' q d') rank ∧
    HasCM (mul o P a b q d) ∧ ¬ HasCM (mul o P a' b' q d')

variable [Numbered B] [Numbered G]

theorem universalIff (h : Grid.Support P) (q : Nat → Nat → G) :
    Universal o P q ↔ Grid.Wide P := by
  constructor
  · intro u
    exact (Lift.universalIff h q).mp fun a b d c =>
      forgetBottom (toTight o (u a b d c))
  · exact fun w _ _ _ c => (bridge o).mpr ((classification h c).mpr (.inl w))

theorem possibleIff (h : Grid.Support P) (q : Nat → Nat → G) :
    Possible o P q ↔ Grid.Wide P ∨ GoodRow P ∨ GoodCol P := by
  constructor
  · rintro ⟨a,b,d,c,r⟩
    rcases (classification h c).mp (toTight o r) with w|⟨f,t,z⟩|⟨f,t,z⟩
    · exact .inl w
    · have sub (i) (v : ¬ P (b 0 0) i ∨ i = a 0) : Grid.Miss a i ∨ i = a 0 := by
        rcases v with u|u
        · exact .inl (fun ⟨k,e⟩ => u (e ▸ c.linked 0 0 k))
        · exact .inr u
      exact .inr (.inl ⟨b 0 0,a 0,c.linked 0 0 0,f,fun i e => t i (sub i e),
        fun i j v w => z i j (sub i v) (sub j w)⟩)
    · have sub (i) (v : ¬ P i (a 0) ∨ i = b 0 0) : Grid.Key b i := by
        rcases v with u|u
        · exact .inl (fun s r eq => u (eq ▸ c.linked s r 0))
        · exact .inr u
      exact .inr (.inr ⟨a 0,b 0 0,c.linked 0 0 0,f,fun i e => t i (sub i e),
        fun i j v w => z i j (sub i v) (sub j w)⟩)
  · rintro (w|⟨l,j,p,f,into,inj⟩|⟨j,r,p,f,into,inj⟩)
    · obtain ⟨l,p⟩ := h.cols 0
      obtain ⟨a,b,d,_,_,c,_⟩ := Lift.onePoint h q 0 l p
      exact ⟨a,b,d,c,(universalIff o h q).mpr w a b d c⟩
    · let a := fun i : Nat => if i = 0 then j else if P l (i-1) then i-1 else j
      let b := fun _ _ : Nat => l
      have link : Grid.Linked P a b := by
        intro _ _ t
        unfold a b
        split
        · exact p
        split
        · assumption
        · exact p
      have c : Compat P a b q (canonical a b q) :=
        compatIff.mpr ⟨link,flatOfSingleton q (.inr ⟨l,fun _ _ => rfl⟩),rfl⟩
      have sub (i) (t : Grid.Miss a i ∨ i = a 0) : ¬ P l i ∨ i = j := by
        rcases t with g|g
        · exact .inl (fun e => g ⟨i+1,by simp [a,e]⟩)
        · exact .inr (by simpa [a] using g)
      exact ⟨a,b,_,c,(bridge o).mpr ((classification h c).mpr (.inr (.inl
        ⟨f,fun i e => into i (sub i e),fun i k v w => inj i k (sub i v) (sub k w)⟩)))⟩
    · let a := fun _ : Nat => j
      let b := fun u _ : Nat => if u = 0 then r else if P (u-1) j then u-1 else r
      have link : Grid.Linked P a b := by
        intro u v t
        unfold a b
        split
        · exact p
        split <;> assumption
      have c : Compat P a b q (canonical a b q) :=
        compatIff.mpr ⟨link,flatOfSingleton q (.inl ⟨j,fun _ => rfl⟩),rfl⟩
      have sub (i) (t : Grid.Key b i) : ¬ P i j ∨ i = r := by
        rcases t with g|g
        · exact .inl (fun e => g (i+1) 0 (by simp [b,e]))
        · exact .inr (by simpa [b] using g)
      exact ⟨a,b,_,c,(bridge o).mpr ((classification h c).mpr (.inr (.inr
        ⟨f,fun i e => into i (sub i e),fun i k v w => inj i k (sub i v) (sub k w)⟩)))⟩

theorem switchIff (h : Grid.Support P) (q : Nat → Nat → G) :
    Switchable o P q ↔ ¬ Grid.Wide P ∧ (GoodRow P ∨ GoodCol P) := by
  constructor
  · rintro ⟨a,b,d,a',b',d',c,c',_,u,v⟩
    have nw : ¬ Grid.Wide P := fun w => v ((universalIff o h q).mpr w a' b' d' c')
    exact ⟨nw,((possibleIff o h q).mp ⟨a,b,d,c,u⟩).resolve_left nw⟩
  · rintro ⟨nw,t⟩
    obtain ⟨a,b,d,c,u⟩ := (possibleIff o h q).mpr (.inr t)
    obtain ⟨l,p⟩ := h.cols 0
    obtain ⟨a',b',d',_,_,c',w⟩ := Lift.onePoint h q 0 l p
    exact ⟨a,b,d,a',b',d',c,c',sameGrid o h c c',u,
      fun v => nw (w.mp (forgetBottom (toTight o v)))⟩

theorem trichotomy (h : Grid.Support P) (q : Nat → Nat → G) :
    (Universal o P q ↔ Grid.Wide P) ∧
    (Switchable o P q ↔ ¬ Grid.Wide P ∧ (GoodRow P ∨ GoodCol P)) ∧
    (¬ Possible o P q ↔ ¬ Grid.Wide P ∧ ¬ GoodRow P ∧ ¬ GoodCol P) := by
  refine ⟨universalIff o h q,switchIff o h q,?_⟩
  rw [possibleIff o h q,not_or,not_or]

/-- Remove (1,0) from the one-column cross, insert (1,1), and let the
parameter specify whether (0,1) is still present. -/
def table (keep : Prop) (l j : Nat) : Prop :=
  (l = 0 ∧ (j ≠ 1 ∨ keep)) ∨ (j = 0 ∧ l ≠ 1) ∨ (l = 1 ∧ j = 1)

theorem supports (keep : Prop) : Grid.Support (table keep) := by
  constructor
  · intro j
    by_cases e : j = 1
    · exact ⟨1,.inr (.inr ⟨rfl,e⟩)⟩
    · exact ⟨0,.inl ⟨rfl,.inl e⟩⟩
  · intro l
    by_cases e : l = 1
    · exact ⟨1,.inr (.inr ⟨e,rfl⟩)⟩
    · exact ⟨0,.inr (.inl ⟨rfl,e⟩)⟩

theorem small (keep : Prop) : ¬ Grid.Wide (table keep) := by
  intro w
  obtain ⟨l,j,hl,hj,t⟩ := w 1
  unfold table at t
  omega

theorem deep (keep : Prop) (j : Nat) : Grid.Deep (table keep) j ↔ j = 0 := by
  constructor
  · intro h
    obtain ⟨l,hl,p⟩ := h 1
    unfold table at p
    omega
  · rintro rfl n
    exact ⟨n+2,by omega,.inr (.inl ⟨rfl,by omega⟩)⟩

theorem rich (keep : Prop) (l : Nat) : Grid.Rich (table keep) l ↔ l = 0 := by
  constructor
  · intro h
    obtain ⟨j,hj,p⟩ := h 1
    unfold table at p
    omega
  · rintro rfl n
    exact ⟨n+2,by omega,.inl ⟨rfl,.inl (by omega)⟩⟩

theorem noColumn : ¬ GoodCol (table False) := by
  rintro ⟨j,r,p,f,h,k⟩
  have hole : ∃ l, ¬ table False l j := by
    by_cases t : j = 0
    · exact ⟨1,by unfold table; omega⟩
    · exact ⟨2,by unfold table; omega⟩
  obtain ⟨l,e⟩ := hole
  have eq := k l r (.inl e) (.inr rfl)
    (((rich _ _).mp (h l (.inl e))).trans ((rich _ _).mp (h r (.inr rfl))).symm)
  exact e (eq.symm ▸ p)

theorem noRow : ¬ GoodRow (table False) := by
  have e : Transpose.flip (table False) = table False := by
    funext l j
    apply propext
    grind [Transpose.flip,table]
  rw [GoodRow,e]
  exact noColumn

theorem hasRow : GoodRow (table True) := by
  have line (i) : table True 0 i := .inl ⟨rfl,.inr trivial⟩
  refine ⟨0,0,line 0,fun _ => 0,fun _ _ => (deep True _).mpr rfl,?_⟩
  intro i j a b _
  exact (a.resolve_left (fun t => t (line i))).trans (b.resolve_left (fun t => t (line j))).symm

theorem infiniteRow : Lift.GoodRow (table False) := by
  have miss (i) (t : ¬ table False 0 i) : i = 1 := by
    unfold table at t
    omega
  exact ⟨0,fun _ => 0,fun _ _ => (deep False _).mpr rfl,
    fun i j a b _ => (miss i a).trans (miss j b).symm⟩

theorem oneCell (q : Nat → Nat → G) :
    Grid.Support (table True) ∧ Grid.Support (table False) ∧
    ¬ Grid.Wide (table True) ∧ ¬ Grid.Wide (table False) ∧
    Grid.Deep (table True) = Grid.Deep (table False) ∧
    Grid.Rich (table True) = Grid.Rich (table False) ∧
    (∀ l j, table True l j ↔ table False l j ∨ (l = 0 ∧ j = 1)) ∧
    ¬ table False 0 1 ∧ Switchable o (table True) q ∧ ¬ Possible o (table False) q ∧
    Lift.Switchable (table False) q := by
  refine ⟨supports _,supports _,small _,small _,?_,?_,?_,?_,?_,?_,?_⟩
  · funext j
    apply propext
    rw [deep,deep]
  · funext l
    apply propext
    rw [rich,rich]
  · intro l j
    grind [table]
  · simp [table]
  · exact (switchIff o (supports _) q).mpr ⟨small _,.inl hasRow⟩
  · exact ((trichotomy o (supports _) q).2.2).mpr ⟨small _,noRow,noColumn⟩
  · exact (Lift.switchIff (supports _) q).mpr ⟨small _,.inl infiniteRow⟩

/-- Equicardinality here uses the actual sets, not numerical truncations. -/
def Balanced (P : Nat → Nat → Prop) (a : Nat → Nat) : Prop :=
  ∃ u : Subtype (Grid.Miss a) → Subtype (Grid.Deep P), Function.Bijective u

variable {a : Nat → Nat} {b : Nat → Nat → Nat}
  {q : Nat → Nat → G} {d : Nat → Nat → Nat → G}

theorem exhausted (no : ¬ Plus P a) {f : Nat → Nat}
    (into : ∀ i, Grid.Miss a i → Grid.Deep P (f i))
    (inj : ∀ i j, Grid.Miss a i → Grid.Miss a j → f i = f j → i = j)
    (j : Nat) (h : Grid.Deep P j) : ∃ i, Grid.Miss a i ∧ f i = j := by
  apply Classical.byContradiction
  intro over
  apply no
  have ne (i) (t : Grid.Miss a i) : i ≠ a 0 := fun e => t ⟨0,e.symm⟩
  refine ⟨fun i => if i = a 0 then j else f i,?_,?_⟩
  · rintro i (t|rfl)
    · simp only [ite_eq_right (ne _ t)]
      exact into i t
    · simp only [ite_true]
      exact h
  · rintro i k (u|rfl) (v|rfl) e <;> simp only at e
    · rw [ite_eq_right (ne _ u),ite_eq_right (ne _ v)] at e
      exact inj i k u v e
    · rw [ite_eq_right (ne _ u),ite_true] at e
      exact (over ⟨i,u,e⟩).elim
    · rw [ite_true,ite_eq_right (ne _ v)] at e
      exact (over ⟨k,v,e.symm⟩).elim
    · rfl

theorem balancedIff (nw : ¬ Grid.Wide P) :
    Balanced P a ↔ Grid.Fits P a ∧ ¬ Plus P a := by
  constructor
  · rintro ⟨f,fi,fs⟩
    let u := fun i => if h : Grid.Miss a i then (f ⟨i,h⟩).val else 0
    have fit : Grid.Fits P a := by
      refine ⟨u,fun i t => ?_,?_⟩
      · unfold u
        rw [dite_eq_left t]
        exact (f ⟨i,t⟩).property
      · intro i j s t e
        unfold u at e
        rw [dite_eq_left s,dite_eq_left t] at e
        exact congrArg Subtype.val (fi (Subtype.ext e))
    refine ⟨fit,?_⟩
    rintro ⟨g,w,inj⟩
    let A := fun i => Grid.Miss a i ∨ i = a 0
    let v := fun i => if t : A i then (fs ⟨g i,w i t⟩).choose.val else 0
    have loc (i) (t : A i) : ∃ x : Subtype (Grid.Miss a), x.val = v i ∧ (f x).val = g i := by
      exact ⟨(fs ⟨g i,w i t⟩).choose,by unfold v; rw [dite_eq_left t],
        congrArg Subtype.val (fs ⟨g i,w i t⟩).choose_spec⟩
    have vi (i j) (s : A i) (t : A j) (eq : v i = v j) : i = j := by
      obtain ⟨x,hx,fx⟩ := loc i s
      obtain ⟨y,hy,fy⟩ := loc j t
      have e : x = y := Subtype.ext (hx.trans (eq.trans hy.symm))
      rw [e] at fx
      exact inj i j s t (fx.symm.trans fy)
    obtain ⟨n,bd⟩ := missesBounded nw fit
    obtain ⟨π,bij,agree⟩ := Grid.extendPrefix A v vi (max n (a 0) + 1)
    have into (i) (t : A i) : Grid.Miss a (π i) := by
      obtain ⟨x,hx,_⟩ := loc i t
      have le : i ≤ max n (a 0) := by
        rcases t with s|rfl
        · exact Nat.le_trans (bd _ s) (Nat.le_max_left _ _)
        · exact Nat.le_max_right _ _
      rw [agree i (Nat.lt_succ_of_le le) t,← hx]
      exact x.property
    have smallSet : Cut.Small (Grid.Miss a) := Lift.Count.enumerate ⟨n,bd⟩
    have eq := Cut.saturate smallSet bij.1 (fun i t => into i (.inl t))
    exact ((eq _).mp (into _ (.inr rfl))) ⟨0,rfl⟩
  · rintro ⟨⟨f,into,inj⟩,no⟩
    refine ⟨fun x => ⟨f x.val,into _ x.property⟩,?_,?_⟩
    · intro x y e
      exact Subtype.ext (inj _ _ x.property y.property (congrArg Subtype.val e))
    · intro y
      obtain ⟨i,t,e⟩ := exhausted no into inj y.val y.property
      exact ⟨⟨i,t⟩,Subtype.ext e⟩

theorem exclusive (c : Grid.Linked P a b) (nw : ¬ Grid.Wide P) (fit : Grid.Fits P a) :
    ¬ Grid.Extra P b := by
  intro e
  obtain ⟨n,bd⟩ := missesBounded nw fit
  obtain ⟨k,miss⟩ := Grid.imageBound nw (Grid.fewGaps nw e) c
  have := bd _ (miss (n+k+1) (by omega))
  omega

theorem critical (h : Grid.Support P) (c : Compat P a b q d) :
    HasCM (Lift.op P a b q d) ∧ ¬ HasCM (mul o P a b q d) ↔
      ¬ Grid.Wide P ∧ Balanced P a := by
  rw [Lift.classification h c,bridge o,classification h c]
  constructor
  · rintro ⟨old,no⟩
    have nw : ¬ Grid.Wide P := fun v => no (.inl v)
    have fit := (old.resolve_left nw).resolve_right (fun v => no (.inr (.inr v)))
    exact ⟨nw,(balancedIff nw).mpr ⟨fit,fun t => no (.inr (.inl t))⟩⟩
  · rintro ⟨nw,e⟩
    obtain ⟨fit,no⟩ := (balancedIff nw).mp e
    exact ⟨.inr (.inl fit),fun t => exclusive c.linked nw fit
      ((t.resolve_left nw).resolve_left no)⟩

end Compact.Flip
