import Criterion

/- Fix the entire labelled middle table. Vary the nonzero connection.
   The following predicates mention only the unlabelled support. -/
namespace Lift
open Layers
open scoped Classical
variable {G : Type} [Grp G] [Numbered G] {P : Nat → Nat → Prop}

def GoodRow (P : Nat → Nat → Prop) : Prop :=
  ∃ l, Count.FitsIn (fun i => ¬ P l i) (Grid.Deep P)

def GoodCol (P : Nat → Nat → Prop) : Prop :=
  ∃ j r, P r j ∧ Count.FitsIn (fun l => ¬ P l j ∨ l = r) (Grid.Rich P)

def Possible (P : Nat → Nat → Prop) (q : Nat → Nat → G) : Prop :=
  ∃ a b d, Compat P a b q d ∧ HasCM (op P a b q d)

def Universal (P : Nat → Nat → Prop) (q : Nat → Nat → G) : Prop :=
  ∀ a b d, Compat P a b q d → HasCM (op P a b q d)

def Switchable (P : Nat → Nat → Prop) (q : Nat → Nat → G) : Prop :=
  ∃ a b d a' b' d', Compat P a b q d ∧ Compat P a' b' q d' ∧
    SameData (op P a b q d) (op P a' b' q d') rank ∧
    HasCM (op P a b q d) ∧ ¬ HasCM (op P a' b' q d')

theorem onePoint (h : Grid.Support P) (q : Nat → Nat → G) (j l : Nat) (p : P l j) :
    ∃ a b d, (∀ t, a t = j) ∧ (∀ u v, b u v = l) ∧ Compat P a b q d ∧
      (HasCM (op P a b q d) ↔ Grid.Wide P) := by
  let a := fun _ : Nat => j
  let b := fun _ _ : Nat => l
  have c : Compat P a b q (canonical a b q) :=
    compatIff.mpr ⟨fun _ _ _ => p,flatOfSingleton q (.inl ⟨j,fun _ => rfl⟩),rfl⟩
  refine ⟨a,b,_,fun _ => rfl,fun _ _ => rfl,c,?_⟩
  rw [classification h c]
  refine ⟨?_,Or.inl⟩
  rintro (w|f|e)
  · exact w
  · apply Classical.byContradiction
    intro nw
    obtain ⟨_,k,_,sm⟩ := Grid.narrow nw
    obtain ⟨π,bij,u⟩ := (Grid.capacityIff.mpr (.inr f)).resolve_left nw
    obtain ⟨n,bd⟩ := Grid.finiteSlots k (Grid.Miss a)
      (fun _ => ⟨π,bij.1,fun i _ t => sm _ (u i t)⟩)
    have t : Grid.Miss a (n+j+1) := by
      rintro ⟨_,z⟩
      unfold a at z
      omega
    have := bd _ t
    omega
  · apply Classical.byContradiction
    intro nw
    exact Grid.fewGaps nw e (fun t => ⟨t+l+1,by omega,fun _ _ => by unfold b; omega⟩)

theorem universalIff (h : Grid.Support P) (q : Nat → Nat → G) :
    Universal P q ↔ Grid.Wide P := by
  constructor
  · intro all
    obtain ⟨l,p⟩ := h.cols 0
    obtain ⟨a,b,d,_,_,c,w⟩ := onePoint h q 0 l p
    exact w.mp (all a b d c)
  · exact fun w _ _ _ c => (classification h c).mpr (.inl w)

theorem possibleIff (h : Grid.Support P) (q : Nat → Nat → G) :
    Possible P q ↔ Grid.Wide P ∨ GoodRow P ∨ GoodCol P := by
  constructor
  · rintro ⟨a,b,d,c,u⟩
    rcases (classification h c).mp u with w|⟨f,t,z⟩|⟨f,t,z⟩
    · exact .inl w
    · have sub (i) (e : ¬ P (b 0 0) i) : Grid.Miss a i := by
        rintro ⟨k,rfl⟩
        exact e (c.linked 0 0 k)
      exact .inr (.inl ⟨b 0 0,f,fun i e => t i (sub i e),
        fun i j v w => z i j (sub i v) (sub j w)⟩)
    · have sub (i) (e : ¬ P i (a 0) ∨ i = b 0 0) : Grid.Key b i := by
        rcases e with v|v
        · exact .inl (fun s r eq => v (eq ▸ c.linked s r 0))
        exact .inr v
      exact .inr (.inr ⟨a 0,b 0 0,c.linked 0 0 0,f,fun i e => t i (sub i e),
        fun i j v w => z i j (sub i v) (sub j w)⟩)
  · rintro (w|⟨l,f,into,inj⟩|⟨j,r,p,f,into,inj⟩)
    · obtain ⟨l,p⟩ := h.cols 0
      obtain ⟨a,b,d,_,_,c,t⟩ := onePoint h q 0 l p
      exact ⟨a,b,d,c,t.mpr w⟩
    · obtain ⟨j,p⟩ := h.rows l
      let a := fun i => if P l i then i else j
      let b := fun _ _ : Nat => l
      have link : Grid.Linked P a b := by
        intro _ _ t
        unfold a b
        split <;> assumption
      have c : Compat P a b q (canonical a b q) :=
        compatIff.mpr ⟨link,flatOfSingleton q (.inr ⟨l,fun _ _ => rfl⟩),rfl⟩
      have sub (i) (t : Grid.Miss a i) : ¬ P l i :=
        fun e => t ⟨i,ite_eq_left e⟩
      exact ⟨a,b,_,c,(classification h c).mpr (.inr (.inl
        ⟨f,fun i e => into i (sub i e),fun i k v w => inj i k (sub i v) (sub k w)⟩))⟩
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
      exact ⟨a,b,_,c,(classification h c).mpr (.inr (.inr
        ⟨f,fun i e => into i (sub i e),fun i k v w => inj i k (sub i v) (sub k w)⟩))⟩

theorem switchIff (h : Grid.Support P) (q : Nat → Nat → G) :
    Switchable P q ↔ ¬ Grid.Wide P ∧ (GoodRow P ∨ GoodCol P) := by
  constructor
  · rintro ⟨a,b,d,a',b',d',c,c',_,u,v⟩
    have nw : ¬ Grid.Wide P := fun w => v ((universalIff h q).mpr w a' b' d' c')
    exact ⟨nw,((possibleIff h q).mp ⟨a,b,d,c,u⟩).resolve_left nw⟩
  · rintro ⟨nw,t⟩
    obtain ⟨a,b,d,c,u⟩ := (possibleIff h q).mpr (.inr t)
    obtain ⟨l,p⟩ := h.cols 0
    obtain ⟨a',b',d',_,_,c',w⟩ := onePoint h q 0 l p
    exact ⟨a,b,d,a',b',d',c,c',sameGrid h c c',u,fun v => nw (w.mp v)⟩

end Lift
