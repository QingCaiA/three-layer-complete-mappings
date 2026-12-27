import CutChain

namespace Cut
open Layers
open scoped Classical
noncomputable section

variable {X Y : Type} {r : X → X → Prop} {x y : X} {op : X → X → X}

/-- The oriented edge x to y is allowed by a single non-increasing permutation.
The infinite path has distinct elements, not necessarily distinct classes. -/
def Move (r : X → X → Prop) (x y : X) : Prop :=
  (r x y ∧ r y x) ∨
  ∃ u : Int → X, Function.Injective u ∧ u 0 = x ∧ u 1 = y ∧ ∀ i, r (u i) (u (i+1))

theorem pathPerm {u : Int → X} (inj : Function.Injective u)
    (refl : ∀ t, r t t) (h : ∀ i, r (u i) (u (i+1))) :
    ∃ f : X → X, Function.Bijective f ∧ (∀ t, r t (f t)) ∧ f (u 0) = u 1 := by
  let f := fun t => if v : ∃ i, u i = t then u (v.choose+1) else t
  have step (i) : f (u i) = u (i+1) := by
    have v : ∃ j, u j = u i := ⟨i,rfl⟩
    unfold f
    rw [dite_eq_left v,inj v.choose_spec]
  have fixed (z) (e : ¬ ∃ i, u i = z) : f z = z := dite_eq_right e
  refine ⟨f,⟨?_,?_⟩,?_,step 0⟩
  · intro z w e
    by_cases a : ∃ i, u i = z <;> by_cases b : ∃ i, u i = w
    · obtain ⟨i,rfl⟩ := a
      obtain ⟨j,rfl⟩ := b
      rw [step,step] at e
      have := inj e
      exact congrArg u (by omega)
    · obtain ⟨i,rfl⟩ := a
      rw [step,fixed w b] at e
      exact (b ⟨_,e⟩).elim
    · obtain ⟨j,rfl⟩ := b
      rw [fixed z a,step] at e
      exact (a ⟨_,e.symm⟩).elim
    · rwa [fixed z a,fixed w b] at e
  · intro z
    by_cases a : ∃ i, u i = z
    · obtain ⟨i,rfl⟩ := a
      exact ⟨u (i-1),by rw [step,Int.sub_add_cancel]⟩
    · exact ⟨z,fixed z a⟩
  · intro z
    by_cases a : ∃ i, u i = z
    · obtain ⟨i,rfl⟩ := a
      rw [step]
      exact h i
    · rw [fixed z a]
      exact refl z

theorem orbit {f : X → X} (hf : Function.Bijective f) (x : X) :
    ∃ u : Int → X, u 0 = x ∧ ∀ i, u (i+1) = f (u i) := by
  let g := fun t => (hf.2 t).choose
  let next : Nat → X := Nat.rec x (fun _ z => f z)
  let prev : Nat → X := Nat.rec x (fun _ z => g z)
  let u : Int → X
    | .ofNat n => next n
    | .negSucc n => prev (n+1)
  refine ⟨u,rfl,?_⟩
  intro i
  cases i with
  | ofNat n => rfl
  | negSucc n =>
    have e : f (prev (n+1)) = prev n := (hf.2 _).choose_spec
    cases n <;> exact e.symm

theorem stepMove {f : X → X} (hf : Function.Bijective f) (h : ∀ t, r t (f t))
    (tr : ∀ a b c, r a b → r b c → r a c) (refl : ∀ t, r t t) (x : X) :
    Move r x (f x) := by
  by_cases back : r (f x) x
  · exact .inl ⟨h x,back⟩
  obtain ⟨u,z,s⟩ := orbit hf x
  have one : u 1 = f x := (s 0).trans (congrArg f z)
  have step (i) : r (u i) (u (i+1)) := by rw [s]; exact h _
  have forward (i j : Int) (eq : u i = u j) (n : Nat) : u (i+n) = u (j+n) := by
    induction n with
    | zero => simpa using eq
    | succ n ih =>
      rw [show i+↑(n+1) = i+n+1 by omega,show j+↑(n+1) = j+n+1 by omega,s,s,ih]
  have backward (i j : Int) (eq : u i = u j) (n : Nat) : u (i-n) = u (j-n) := by
    induction n with
    | zero => simpa using eq
    | succ n ih =>
      apply hf.1
      rw [← s,← s,show i-↑(n+1)+1 = i-n by omega,show j-↑(n+1)+1 = j-n by omega]
      exact ih
  have no (i j : Int) (lt : i < j) (eq : u i = u j) : False := by
    have t : u 0 = u (j-i) := by
      by_cases b : i ≤ 0
      · have e := forward i j eq (-i).toNat
        rwa [show i + ↑(-i).toNat = 0 by omega,show j + ↑(-i).toNat = j-i by omega] at e
      · have e := backward i j eq i.toNat
        rwa [show i - ↑i.toNat = 0 by omega,show j - ↑i.toNat = j-i by omega] at e
    have go (n : Nat) : r (u 1) (u (1+n)) := by
      induction n with
      | zero => exact refl _
      | succ n ih =>
        rw [show (1 : Int)+↑(n+1) = 1+n+1 by omega]
        exact tr _ _ _ ih (step _)
    have w := go (j-i-1).toNat
    rw [show (1 : Int)+↑(j-i-1).toNat = j-i by omega,← t,z,one] at w
    exact back w
  refine .inr ⟨u,?_,z,one,step⟩
  intro i j e
  have a : ¬ i < j := fun h => no i j h e
  have b : ¬ j < i := fun h => no j i h e.symm
  omega

theorem moveIff (tr : ∀ a b c, r a b → r b c → r a c) (refl : ∀ t, r t t) :
    Move r x y ↔ ∃ f : X → X, Function.Bijective f ∧ (∀ t, r t (f t)) ∧ f x = y := by
  constructor
  · rintro (⟨a,b⟩|⟨u,h,rfl,rfl,p⟩)
    · let f := fun t => if t = x then y else if t = y then x else t
      have inv (t) : f (f t) = t := by unfold f; grind
      refine ⟨f,⟨fun {i j} e =>
        (inv i).symm.trans ((congrArg f e).trans (inv j)),fun t => ⟨_,inv t⟩⟩,?_,by simp [f]⟩
      intro t
      unfold f
      split
      · subst t
        exact a
      split
      · subst t
        exact b
      exact refl t
    · exact pathPerm h refl p
  · rintro ⟨f,hf,h,rfl⟩
    exact stepMove hf h tr refl _

def Separates (op : X → X → X) (σ : X → Y) :=
  ∀ a b, Move (rightIdeal op) a b ∨ Move (leftIdeal op) a b → σ a = σ b

theorem rightChain (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (a b c : X) (h : rightIdeal op a b) (k : rightIdeal op b c) : rightIdeal op a c := by
  rcases h with rfl|⟨t,rfl⟩
  · exact k
  rcases k with rfl|⟨s,rfl⟩
  · exact .inr ⟨_,rfl⟩
  · exact .inr ⟨_,(assoc _ _ _).symm⟩

theorem leftChain (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (a b c : X) (h : leftIdeal op a b) (k : leftIdeal op b c) : leftIdeal op a c := by
  rcases h with rfl|⟨t,rfl⟩
  · exact k
  rcases k with rfl|⟨s,rfl⟩
  · exact .inr ⟨_,rfl⟩
  · exact .inr ⟨_,assoc _ _ _⟩

theorem selections (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    {f : X → X} (hf : Function.Bijective f) (hg : Function.Bijective (fun x => op x (f x)))
    (x : X) : Move (rightIdeal op) x (op x (f x)) ∧ Move (leftIdeal op) (f x) (op x (f x)) := by
  refine ⟨stepMove hg (fun _ => .inr ⟨_,rfl⟩) (rightChain assoc) (fun _ => .inl rfl) _,?_⟩
  let g := fun t => (hf.2 t).choose
  have fg (t) : f (g t) = t := (hf.2 t).choose_spec
  have gf (t) : g (f t) = t := hf.1 (fg _)
  let w := fun t => op (g t) (f (g t))
  have e (t) : w (f t) = op t (f t) := by unfold w; rw [gf]
  have hw : Function.Bijective w := by
    refine ⟨fun {i j} a => (fg i).symm.trans ((congrArg f (hg.1 a)).trans (fg j)),?_⟩
    intro t
    obtain ⟨i,h⟩ := hg.2 t
    exact ⟨_,(e i).trans h⟩
  rw [← e x]
  exact stepMove hw (fun t => .inr ⟨g t,by unfold w; rw [fg]⟩)
    (leftChain assoc) (fun _ => .inl rfl) _

theorem byMoves (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (σ : X → Y) (h : Separates op σ) :
    HasCM op ↔ ∀ i, Piece op (fun x => σ x = i) := by
  apply partitionIff σ
  intro f hf hg x
  obtain ⟨u,v⟩ := selections assoc hf hg x
  exact ⟨(h _ _ (.inr v)).trans (h _ _ (.inl u)).symm,(h _ _ (.inl u)).symm⟩

def component (op : X → X → X) (x y : X) :=
  ∀ U : X → Prop, Separates op U → U x = U y

theorem components (assoc : ∀ a b c, op (op a b) c = op a (op b c)) :
    HasCM op ↔ ∀ x, Piece op (component op x) := by
  have h : Separates op (component op) := by
    intro a b e
    funext v
    apply propext
    exact ⟨fun t U s => (s a b e).symm.trans (t U s),
      fun t U s => (s a b e).trans (t U s)⟩
  have eq (x) : (fun y => component op y = component op x) = component op x := by
    funext y
    apply propext
    constructor
    · intro t
      have e : component op y y := fun _ _ => rfl
      rwa [t] at e
    · intro t
      funext v
      apply propext
      exact ⟨fun z U s => (t U s).trans (z U s),
        fun z U s => (t U s).symm.trans (z U s)⟩
  rw [byMoves assoc _ h]
  constructor
  · intro t x
    rw [← eq x]
    exact t _
  · intro t U
    by_cases w : ∃ x, component op x = U
    · obtain ⟨x,rfl⟩ := w
      rw [eq]
      exact t x
    · exact emptyPiece (fun x e => w ⟨x,e⟩)

theorem idealByMoves (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    {I : X → Prop} (h : Ideal op I) (s : Separates op I) :
    HasCM op ↔ HasCM (inside h) ∧ HasCM (quotient op I) := by
  refine ⟨?_,fun t => glue h t.1 t.2⟩
  intro cm
  have t := (byMoves assoc _ s).mp cm
  have y : (fun x => I x = True) = I := by funext x; simp
  have n : (fun x => I x = False) = (fun x => ¬ I x) := by funext x; simp
  rw [insideIff,quotientIff]
  unfold Outside
  exact ⟨y ▸ t True,n ▸ t False⟩

end
end Cut
