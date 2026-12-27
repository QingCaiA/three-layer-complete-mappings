import Common
import Green

/-!
The initial strong chain: a rectangular band, a finite rectangular group
and a right-zero band.  A free row at the top suffices to repair the
middle group-coordinate parity obstruction for every connecting map.
-/
namespace Rect
open Layers

abbrev T := Fin 4 × Nat
abbrev M := Fin 3 × Bool

set_option genCtorIdx false in
inductive S where
  | top (p : T)
  | mid (c : M)
  | bot (n : Nat)

def S.ctorIdx (x : S) : Nat := S.casesOn x (fun _ => 0) (fun _ => 1) (fun _ => 2)

open S

def upperOp (x y : T) : T := (x.1,y.2)
def midOp (x y : M) : M := (x.1,x.2 ^^ y.2)
def lowerOp (_ y : Nat) := y

def down (σ : Fin 4 → Fin 3) (p : T) : M := (σ p.1,false)
def low (_ : M) : Nat := 0
def direct (_ : T) : Nat := 0

theorem compatible (σ : Fin 4 → Fin 3) :
    (∀ p q, down σ (upperOp p q) = midOp (down σ p) (down σ q)) ∧
    (∀ x y, low (midOp x y) = lowerOp (low x) (low y)) ∧
    (∀ p q, direct (upperOp p q) = lowerOp (direct p) (direct q)) ∧
    (∀ p, low (down σ p) = direct p) := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem allUpperMaps (d : T → M)
    (h : ∀ p q, d (upperOp p q) = midOp (d p) (d q)) :
    ∃ σ, d = down σ := by
  refine ⟨fun i => (d (i,0)).1, ?_⟩
  funext p
  have first := congrArg Prod.fst (h (p.1,0) p)
  refine Prod.ext first ?_
  have b : (d p).2 = ((d p).2 ^^ (d p).2) := congrArg Prod.snd (h p p)
  exact b.trans (Bool.xor_self _)

def op (σ : Fin 4 → Fin 3) : S → S → S
  | top p, top q => top (upperOp p q)
  | top p, mid y => mid (midOp (down σ p) y)
  | mid x, top q => mid (midOp x (down σ q))
  | mid x, mid y => mid (midOp x y)
  | top p, bot n => bot (lowerOp (direct p) n)
  | mid x, bot n => bot (lowerOp (low x) n)
  | bot n, top q => bot (lowerOp n (direct q))
  | bot n, mid y => bot (lowerOp n (low y))
  | bot n, bot m => bot (lowerOp n m)

theorem assoc (σ : Fin 4 → Fin 3) (x y z : S) :
    op σ (op σ x y) z = op σ x (op σ y z) := by
  cases x <;> cases y <;> cases z <;>
    first | rfl | simp [op,midOp,down,upperOp]

theorem regular (σ : Fin 4 → Fin 3) : Regular (op σ) := by
  intro x
  refine ⟨x,?_⟩
  cases x <;> first | rfl | simp [op,midOp]

theorem nonInverse (σ : Fin 4 → Fin 3) : NonInverse (op σ) :=
  ⟨mid (0,false),mid (0,false),mid (1,false),by simp,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

def rank : S → Nat
  | top _ => 2
  | mid _ => 1
  | bot _ => 0

theorem level (σ : Fin 4 → Fin 3) (x y : S) :
    rank (op σ x y) = min (rank x) (rank y) := by
  cases x <;> cases y <;> rfl

theorem graded (σ : Fin 4 → Fin 3) : Graded (op σ) rank := by
  refine gradedMin (assoc σ) (level σ) ?_
  intro x y h
  cases x <;> cases y <;> simp [rank] at h
  · exact ⟨top _,top _,rfl⟩
  · rename_i a b
    exact ⟨mid a,mid b,by simp [op,midOp]⟩
  · exact ⟨bot 0,bot _,rfl⟩

theorem within (σ τ : Fin 4 → Fin 3) (x y : S) (h : rank x = rank y) :
    op σ x y = op τ x y := by
  cases x <;> cases y <;> first | rfl | simp [rank] at h

def encode : S → Nat
  | top (i,n) => 6 + 5*n + i.val
  | mid (i,b) => 2*i.val + b.toNat
  | bot n => 6 + 5*n + 4

theorem denumerable : Denumerable S := by
  refine ⟨⟨encode,?_⟩,⟨bot,fun {_ _} h => bot.inj h⟩⟩
  intro x y h
  rcases x with ⟨i,n⟩ | ⟨i,_|_⟩ | n <;> rcases y with ⟨j,m⟩ | ⟨j,_|_⟩ | m <;>
    simp [encode] at h ⊢ <;> first | omega | constructor <;> omega

/- A two-element group character gives an obstruction for any finite table,
even without assuming associativity. -/
def parity {A : Type} (χ : A → Bool) (xs : List A) :=
  xs.foldr (fun x b => χ x ^^ b) false

private theorem nodupMap {A : Type} {f : A → A} (h : Function.Injective f)
    (xs : List A) (d : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [List.nodup_cons] at d
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih d.2⟩
    intro u
    obtain ⟨x,hx,e⟩ := List.mem_map.mp u
    exact d.1 ((h e) ▸ hx)

private theorem parityPerm {A : Type} (χ : A → Bool) (xs : List A)
    (d : xs.Nodup) (full : ∀ x, x ∈ xs) {f : A → A} (h : Function.Bijective f) :
    parity χ (xs.map f) = parity χ xs := by
  have p : (xs.map f).Perm xs := by
    refine (List.perm_ext_iff_of_nodup (nodupMap h.1 xs d) d).mpr ?_
    intro a
    obtain ⟨x,hx⟩ := h.2 a
    exact ⟨fun _ => full a,fun _ => List.mem_map.mpr ⟨x,full x,hx⟩⟩
  exact p.foldr_eq' (f := fun x b => χ x ^^ b)
    (fun _ _ _ _ _ => Bool.xor_left_comm _ _ _) false

private theorem parityProduct {A : Type} (m : A → A → A) (χ : A → Bool)
    (hom : ∀ x y, χ (m x y) = (χ x ^^ χ y)) (f : A → A) (xs : List A) :
    parity χ (xs.map (fun x => m x (f x))) = (parity χ xs ^^ parity χ (xs.map f)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [parity,List.map_cons,List.foldr_cons,hom] at ih ⊢
    rw [ih, Bool.xor_assoc, Bool.xor_left_comm (χ (f a)), ← Bool.xor_assoc]

theorem xorObstruction {A : Type} (m : A → A → A) (χ : A → Bool)
    (hom : ∀ x y, χ (m x y) = (χ x ^^ χ y))
    (xs : List A) (d : xs.Nodup) (full : ∀ x, x ∈ xs) (odd : parity χ xs = true) :
    ¬ HasCM m := by
  rintro ⟨f,h,k⟩
  have e := parityProduct m χ hom f xs
  rw [parityPerm χ xs d full k,parityPerm χ xs d full h,odd] at e
  exact Bool.noConfusion e

def allM : List M := [(0,false),(0,true),(1,false),(1,true),(2,false),(2,true)]

theorem noMiddle : ¬ HasCM midOp := by
  refine xorObstruction midOp Prod.snd (fun _ _ => rfl) allM (by decide +kernel) ?_ rfl
  rintro ⟨i,b⟩
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl <;> cases b <;> decide +kernel

/- The two bijections on the whole chain.  With the distinguished middle
row at 0, the f-table and the product table have the same outer shifts.
On the four remaining middle inputs both actions are involutions. -/
def move (out : Bool) (i : Fin 3) (b : Bool) : M :=
  if out then (i,b ^^ (i == 2)) else (if b then 2 else 1,i == 2)

def push (out : Bool) : S → S
  | top (i,0) => if i = 0 then mid (0,false) else top (i,0)
  | top (i,1) => if i = 0 then mid (0,true) else top (i,1)
  | top (i,n+2) => if i = 0 then top (0,n) else top (i,n+2)
  | mid (i,b) => if i = 0 then bot b.toNat else mid (move out i b)
  | bot n => bot (n+2)

def pull (out : Bool) : S → S
  | top (i,n) => if i = 0 then top (0,n+2) else top (i,n)
  | mid (i,b) => if i = 0 then top (0,b.toNat) else mid (move out i b)
  | bot 0 => mid (0,false)
  | bot 1 => mid (0,true)
  | bot (n+2) => bot n

theorem pullPush (out : Bool) (x : S) : pull out (push out x) = x := by
  rcases x with ⟨i,n⟩ | ⟨i,b⟩ | n
  · by_cases hi : i = 0
    · subst i
      match n with
      | 0 | 1 | _+2 => rfl
    · match n with
      | 0 | 1 | _+2 => simp [push,pull,hi]
  · have : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases this with rfl|rfl|rfl <;> cases out <;> cases b <;> rfl
  · rfl

theorem pushPull (out : Bool) (x : S) : push out (pull out x) = x := by
  rcases x with ⟨i,n⟩ | ⟨i,b⟩ | n
  · by_cases hi : i = 0
    · subst i
      rfl
    · match n with
      | 0 | 1 | _+2 => simp [pull,push,hi]
  · have : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases this with rfl|rfl|rfl <;> cases out <;> cases b <;> rfl
  · match n with
    | 0 | 1 | _+2 => rfl

theorem pushBij (out : Bool) : Function.Bijective (push out) := by
  refine ⟨?_,fun y => ⟨pull out y,pushPull out y⟩⟩
  intro x y e
  exact (pullPush out x).symm.trans ((congrArg (pull out) e).trans (pullPush out y))

theorem pushProduct {σ : Fin 4 → Fin 3} (h : σ 0 = 0) (x : S) :
    op σ x (push false x) = push true x := by
  rcases x with ⟨i,n⟩ | ⟨i,b⟩ | n
  · by_cases hi : i = 0
    · subst i
      match n with
      | 0 | 1 | _+2 => simp [push,op,down,midOp,upperOp,h]
    · match n with
      | 0 | 1 | _+2 => simp [push,op,upperOp,hi]
  · have : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases this with rfl|rfl|rfl <;> cases b <;> rfl
  · rfl

/- Exchange middle rows without changing the table on either outer layer. -/
def swap (a i : Fin 3) : Fin 3 := if i = 0 then a else if i = a then 0 else i

theorem flipTwice (a i : Fin 3) : swap a (swap a i) = i := by
  unfold swap
  split <;> split <;> simp_all

def relabel (a : Fin 3) : S → S
  | mid (i,b) => mid (swap a i,b)
  | x => x

theorem twice (a : Fin 3) (x : S) : relabel a (relabel a x) = x := by
  cases x <;> simp [relabel,flipTwice]

theorem intertwine (a : Fin 3) (σ : Fin 4 → Fin 3) (x y : S) :
    relabel a (op σ x y) = op (fun i => swap a (σ i)) (relabel a x) (relabel a y) := by
  cases x <;> cases y <;> rfl

def forward (a : Fin 3) (out : Bool) (x : S) :=
  relabel a (push out (relabel a x))

theorem forwardBij (a : Fin 3) (out : Bool) : Function.Bijective (forward a out) := by
  have inv : Function.Bijective (relabel a) := by
    refine ⟨?_,fun y => ⟨relabel a y,twice a y⟩⟩
    intro x y e
    exact (twice a x).symm.trans ((congrArg (relabel a) e).trans (twice a y))
  exact ⟨inv.1.comp ((pushBij out).1.comp inv.1), inv.2.comp ((pushBij out).2.comp inv.2)⟩

theorem product (σ : Fin 4 → Fin 3) (x : S) :
    op σ x (forward (σ 0) false x) = forward (σ 0) true x := by
  have h : swap (σ 0) (σ 0) = 0 := by
    by_cases e : σ 0 = 0 <;> simp [swap,e]
  have k := intertwine (σ 0) σ x (forward (σ 0) false x)
  unfold forward at k ⊢
  rw [twice, pushProduct (σ := fun i => swap (σ 0) (σ i)) h] at k
  exact (twice (σ 0) _).symm.trans (congrArg (relabel (σ 0)) k)

theorem positive (σ : Fin 4 → Fin 3) : HasCM (op σ) := by
  refine ⟨forward (σ 0) false,forwardBij (σ 0) false,?_⟩
  rw [show (fun x => op σ x (forward (σ 0) false x)) = forward (σ 0) true from
    funext (product σ)]
  exact forwardBij (σ 0) true

/- The lower maps may vary as well.  In a compatible system they are
constant.  The particular transversal above never needs their values. -/
theorem allLowerMaps (e : M → Nat)
    (h : ∀ x y, e (midOp x y) = lowerOp (e x) (e y)) :
    ∃ k, ∀ m, e m = k := by
  refine ⟨e (0,false),fun m => ?_⟩
  simpa [midOp,lowerOp] using h m (0,false)

def joined (d : T → M) (e : M → Nat) (v : T → Nat) : S → S → S
  | top p, top q => top (upperOp p q)
  | top p, mid y => mid (midOp (d p) y)
  | mid x, top q => mid (midOp x (d q))
  | mid x, mid y => mid (midOp x y)
  | top p, bot n => bot (lowerOp (v p) n)
  | mid x, bot n => bot (lowerOp (e x) n)
  | bot n, top q => bot (lowerOp n (v q))
  | bot n, mid y => bot (lowerOp n (e y))
  | bot n, bot m => bot (lowerOp n m)

theorem anyConnections (d : T → M) (e : M → Nat) (v : T → Nat)
    (h : ∀ p q, d (upperOp p q) = midOp (d p) (d q)) :
    HasCM (joined d e v) := by
  obtain ⟨σ,rfl⟩ := allUpperMaps d h
  refine ⟨forward (σ 0) false, forwardBij (σ 0) false, ?_⟩
  have k : (fun x => joined (down σ) e v x (forward (σ 0) false x)) =
      forward (σ 0) true := by
    funext x
    refine Eq.trans ?_ (product σ x)
    cases x with
    | top p => cases forward (σ 0) false (top p) <;> rfl
    | mid m => cases forward (σ 0) false (mid m) <;> rfl
    | bot n => rfl
  rw [k]
  exact forwardBij (σ 0) true

end Rect
