import Tight

/- On a transversal fixing every bottom element, opposite multiplication
only has to be checked above the bottom and on its diagonal. Inversion
identifies the opposite group with the given group. -/
namespace Compact.Transpose
open Layers Lift S
open scoped Classical
noncomputable section

structure Pairing where
  pack : Nat × Nat → Nat
  unpack : Nat → Nat × Nat
  decode : ∀ x, unpack (pack x) = x
  encode : ∀ i, pack (unpack i) = i
  origin : pack (0,0) = 0

theorem pairing : Nonempty Pairing := by
  obtain ⟨e,h,j⟩ := backfill code (fun i => (i,0)) codeInjective
    (fun {_ _} w => congrArg Prod.fst w)
  let p := fun x => Grid.swap (e (0,0)) 0 (e x)
  have inj : Function.Injective p := fun {_ _} w => h ((Grid.swapBij _ _).1 w)
  have onto : Function.Surjective p := by
    intro i
    obtain ⟨k,rfl⟩ := (Grid.swapBij (e (0,0)) 0).2 i
    obtain ⟨x,rfl⟩ := j k
    exact ⟨x,rfl⟩
  exact ⟨⟨p,fun i => (onto i).choose,fun x => inj (onto (p x)).choose_spec,
    fun i => (onto i).choose_spec,by simp [p,Grid.swap]⟩⟩

variable (C : Pairing)

theorem atZero : C.unpack 0 = (0,0) := by
  have h := C.decode (0,0)
  rw [C.origin] at h
  exact h

def first (b : Nat → Nat → Nat) (i : Nat) := b (C.unpack i).1 (C.unpack i).2

def last (a : Nat → Nat) (m n : Nat) := a (C.pack (m,n))

def flip (P : Nat → Nat → Prop) (l j : Nat) := P j l

variable {P : Nat → Nat → Prop} {a : Nat → Nat} {b : Nat → Nat → Nat}

theorem supports (h : Grid.Support P) : Grid.Support (flip P) := ⟨h.rows,h.cols⟩

theorem linked (c : Grid.Linked P a b) : Grid.Linked (flip P) (first C b) (last C a) :=
  fun _ _ _ => c _ _ _

theorem omitted (i : Nat) : Grid.Gap (last C a) i ↔ Grid.Miss a i := by
  constructor
  · rintro g ⟨t,rfl⟩
    apply g (C.unpack t).1 (C.unpack t).2
    exact congrArg a (C.encode t)
  · intro h m n e
    exact h ⟨C.pack (m,n),e⟩

theorem missed (m : Nat) : Grid.Miss (first C b) m ↔ Grid.Gap b m := by
  constructor
  · intro h u v e
    apply h
    refine ⟨C.pack (u,v),?_⟩
    rw [first,C.decode]
    exact e
  · rintro h ⟨i,rfl⟩
    exact h (C.unpack i).1 (C.unpack i).2 rfl

theorem extra : Grid.Extra (flip P) (last C a) ↔ Plus P a := by
  have t (i) : Grid.Key (last C a) i ↔ Grid.Miss a i ∨ i = a 0 := by
    rw [Grid.Key,omitted C,last,C.origin]
  unfold Grid.Extra
  simp only [t]
  exact Iff.rfl

theorem plus : Plus (flip P) (first C b) ↔ Grid.Extra P b := by
  have t (i) : (Grid.Miss (first C b) i ∨ i = first C b 0) ↔ Grid.Key b i := by
    rw [missed C,Grid.Key,first,atZero C]
  unfold Plus
  simp only [t]
  exact Iff.rfl

variable {G : Type} [Grp G] {q : Nat → Nat → G} {d : Nat → Nat → Nat → G}

theorem invOf {x y : G} (h : x * y = Grp.one) : Grp.inv x = y := by
  rw [← Hori.reverseUndo x y,h,Grp.mul_one]

theorem invInv (x : G) : Grp.inv (Grp.inv x) = x := invOf (Grp.inv_mul x)

theorem invMul (x y : G) : Grp.inv (x * y) = Grp.inv y * Grp.inv x := by
  apply invOf
  rw [← Grp.assoc,Grp.assoc x y,Grp.mul_inv,Grp.mul_one,Grp.mul_inv]

theorem invTriple (x y z : G) :
    Grp.inv (x * y * z) = Grp.inv z * Grp.inv y * Grp.inv x := by
  rw [invMul,invMul,Grp.assoc]

def label (q : Nat → Nat → G) (l j : Nat) := Grp.inv (q j l)

def weight (d : Nat → Nat → Nat → G) (t m n : Nat) :=
  Grp.inv (d (C.pack (m,n)) (C.unpack t).1 (C.unpack t).2)

theorem compatible (c : Compat P a b q d) :
    Compat (flip P) (first C b) (last C a) (label q) (weight C d) := by
  refine ⟨linked C c.linked,?_⟩
  intro i m n j u v
  unfold weight label first last
  rw [← invTriple,c.rect]

def turn : S G → S G
  | top i m n => top (C.pack (m,n)) (C.unpack i).1 (C.unpack i).2
  | mid i x l => mid l (Grp.inv x) i
  | bot i m n => bot i m n

theorem twice (x : S G) : turn C (turn C x) = x := by
  cases x with
  | top i m n =>
    simp only [turn,C.decode,C.encode]
  | mid i x l => rw [turn,turn,invInv]
  | bot _ _ _ => rfl

def Sync (x y : S G) : Prop := ∀ i m n, x = bot i m n ↔ y = bot i m n

theorem exchanges {x y : S G} (s : Sync x y) :
    turn C (op P a b q d x y) =
      op (flip P) (first C b) (last C a) (label q) (weight C d) (turn C y) (turn C x) := by
  cases x with
  | bot i m n =>
    rw [(s i m n).mp rfl]
    rfl
  | top i m n =>
    cases y with
    | bot t u v => cases (s t u v).mpr rfl
    | top _ _ _ => rfl
    | mid j y k =>
      by_cases h : P (b m n) j <;>
        simp [turn,op,flip,first,last,weight,label,C.decode,C.encode,h,invTriple,base]
  | mid i x l =>
    cases y with
    | bot t u v => cases (s t u v).mpr rfl
    | top j u v =>
      by_cases h : P l (a j) <;>
        simp [turn,op,flip,first,last,weight,label,C.decode,C.encode,h,invTriple,base]
    | mid j y k =>
      by_cases h : P l j <;> simp [turn,op,flip,label,h,invTriple,base]

theorem mapTight {p r : S G → S G → S G}
    (anti : ∀ ⦃x y⦄, Sync x y → turn C (p x y) = r (turn C y) (turn C x))
    (cm : Tight p) : Tight r := by
  obtain ⟨f,hf,hp,bf⟩ := cm
  have it : Function.Injective (turn C (G := G)) :=
    fun {i j} e => (twice C i).symm.trans ((congrArg (turn C) e).trans (twice C j))
  let g := fun y => (hf.2 y).choose
  have gf (x) : g (f x) = x := hf.1 (hf.2 (f x)).choose_spec
  let F := fun y => turn C (g (turn C y))
  have send (x) : F (turn C (f x)) = turn C x := by
    unfold F
    rw [twice,gf]
  have via {A B : S G → S G} (h : Function.Bijective B)
      (eq : ∀ x, A (turn C (f x)) = turn C (B x)) : Function.Bijective A := by
    have onto (y) : ∃ x, turn C (f x) = y := by
      obtain ⟨x,hx⟩ := hf.2 (turn C y)
      exact ⟨x,by rw [hx,twice]⟩
    constructor
    · intro y z e
      obtain ⟨u,rfl⟩ := onto y
      obtain ⟨v,rfl⟩ := onto z
      rw [eq,eq] at e
      rw [h.1 (it e)]
    · intro y
      obtain ⟨x,hx⟩ := h.2 (turn C y)
      exact ⟨turn C (f x),by rw [eq,hx,twice]⟩
  refine ⟨F,via (B := id) ⟨fun {_ _} h => h,fun x => ⟨x,rfl⟩⟩ send,via hp ?_,?_⟩
  · intro x
    have s : Sync x (f x) := fun i m n =>
      ⟨fun e => (congrArg f e).trans (bf i m n),fun e => hf.1 (e.trans (bf i m n).symm)⟩
    rw [send,anti s]
  · intro i m n
    have e := send (bot i m n)
    rw [bf] at e
    exact e

theorem duality :
    Tight (op P a b q d) ↔
      Tight (op (flip P) (first C b) (last C a) (label q) (weight C d)) := by
  refine ⟨mapTight C (fun {_ _} e => exchanges C e),mapTight C ?_⟩
  intro x y s
  have back (v : S G) (i m n) : turn C v = bot i m n ↔ v = bot i m n :=
    ⟨fun e => (twice C v).symm.trans (congrArg (turn C) e),fun e => congrArg (turn C) e⟩
  have z : Sync (turn C y) (turn C x) := fun i m n =>
    (back y i m n).trans ((s i m n).symm.trans (back x i m n).symm)
  have e := exchanges (P := P) (a := a) (b := b) (q := q) (d := d) C z
  rw [twice,twice] at e
  rw [← e,twice]

end
end Compact.Transpose
