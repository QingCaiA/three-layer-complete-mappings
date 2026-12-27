import Std
import Common
import Green

/-!
Three summands in a strong semilattice.  The middle summand is a finite
regular Rees zero-matrix semigroup over the trivial group.  Its internal
zero is distinct from every element of the infinite bottom summand.
-/

namespace Small
open Layers

abbrev T := Fin 4 × Nat

set_option genCtorIdx false in
inductive M where
  | zero
  | cell (i : Fin 4) (a : Bool)

set_option genCtorIdx false in
inductive S where
  | top (p : T)
  | mid (c : M)
  | bot (n : Nat)

def M.ctorIdx (x : M) : Nat := M.casesOn x 0 (fun _ _ => 1)
def S.ctorIdx (x : S) : Nat := S.casesOn x (fun _ => 0) (fun _ => 1) (fun _ => 2)

open S M

def upperOp (x y : T) : T := (x.1,y.2)

def rees : M → M → M
  | cell i a, cell j b => if a = false ∨ j = 0 then cell i b else zero
  | _, _ => zero

def lowerOp (_ y : Nat) := y

def down (σ : Fin 4 → Fin 4) (p : T) : M := cell (σ p.1) false
def low (_ : M) : Nat := 0
def direct (_ : T) : Nat := 0

theorem compatible (σ : Fin 4 → Fin 4) :
    (∀ p q, down σ (upperOp p q) = rees (down σ p) (down σ q)) ∧
    (∀ x y, low (rees x y) = lowerOp (low x) (low y)) ∧
    (∀ p q, direct (upperOp p q) = lowerOp (direct p) (direct q)) ∧
    (∀ p, low (down σ p) = direct p) := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

def op (σ : Fin 4 → Fin 4) : S → S → S
  | top p, top q => top (upperOp p q)
  | top p, mid y => mid (rees (down σ p) y)
  | mid x, top q => mid (rees x (down σ q))
  | mid x, mid y => mid (rees x y)
  | top p, bot n => bot (lowerOp (direct p) n)
  | mid x, bot n => bot (lowerOp (low x) n)
  | bot n, top p => bot (lowerOp n (direct p))
  | bot n, mid x => bot (lowerOp n (low x))
  | bot n, bot m => bot (lowerOp n m)

theorem reesAssoc (x y z : M) : rees (rees x y) z = rees x (rees y z) := by
  rcases x with _|⟨i,a⟩ <;> rcases y with _|⟨j,b⟩ <;> rcases z with _|⟨k,c⟩ <;>
    simp [rees]
  by_cases h : a = false ∨ j = 0 <;> by_cases t : b = false ∨ k = 0 <;>
    simp [h,t]

theorem assoc (σ : Fin 4 → Fin 4) (x y z : S) :
    op σ (op σ x y) z = op σ x (op σ y z) := by
  cases x <;> cases y <;> cases z <;>
    first | rfl | simp only [op,(compatible σ).1,reesAssoc]

def inv : S → S
  | mid (cell _ _) => mid (cell 0 false)
  | x => x

theorem regular (σ : Fin 4 → Fin 4) : Regular (op σ) := by
  intro x
  refine ⟨inv x,?_⟩
  rcases x with p | (_|⟨i,a⟩) | n <;> simp [inv,op,rees,lowerOp,upperOp]

theorem nonInverse (σ : Fin 4 → Fin 4) : NonInverse (op σ) := by
  exact ⟨bot 0, bot 0, bot 1, by simp, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩⟩

def rank : S → Nat
  | top _ => 3
  | mid (cell _ _) => 2
  | mid zero => 1
  | bot _ => 0

theorem bound (σ : Fin 4 → Fin 4) (x y : S) :
    rank (op σ x y) ≤ min (rank x) (rank y) := by
  rcases x with p | (_|⟨i,a⟩) | n <;> rcases y with q | (_|⟨j,b⟩) | m <;>
    simp [op,rank,down,rees] <;> split <;> simp_all

theorem generate (σ : Fin 4 → Fin 4) (x y : S) (h : rank x ≤ rank y) :
    ∃ a b, op σ (op σ a y) b = x := by
  rcases x with p | (_|⟨i,a⟩) | n
  · rcases y with q | (_|⟨j,b⟩) | m <;> simp [rank] at h
    exact ⟨top p,top p,rfl⟩
  · cases y <;> simp [rank] at h
    · exact ⟨mid zero,mid zero,rfl⟩
    · exact ⟨mid zero,mid zero,rfl⟩
  · refine ⟨mid (cell i false),mid (cell 0 a),?_⟩
    rcases y with q | (_|⟨j,b⟩) | m <;> simp [rank] at h <;> simp [op,rees,down]
  · exact ⟨bot n,bot n,by cases y <;> rfl⟩

theorem graded (σ : Fin 4 → Fin 4) : Graded (op σ) rank :=
  ⟨assoc σ,bound σ,generate σ⟩

theorem units (σ : Fin 4 → Fin 4) : LocalUnits (op σ) rank :=
  unitsOfRegular (graded σ) (regular σ)

theorem within (σ τ : Fin 4 → Fin 4) (x y : S) (h : rank x = rank y) :
    op σ x y = op τ x y := by
  rcases x with p | (_|⟨i,a⟩) | n <;> rcases y with q | (_|⟨j,b⟩) | m <;>
    first | rfl | simp [rank] at h

def encode : S → Nat
  | top (i,n) => 9 + 5*n + i.val
  | mid zero => 0
  | mid (cell i a) => 1 + 2*i.val + a.toNat
  | bot n => 9 + 5*n + 4

theorem denumerable : Denumerable S := by
  refine ⟨⟨encode,?_⟩,⟨bot,fun {_ _} h => bot.inj h⟩⟩
  intro x y h
  rcases x with ⟨i,n⟩ | (_|⟨i,_|_⟩) | n <;> rcases y with ⟨j,m⟩ | (_|⟨j,_|_⟩) | m <;>
    simp [encode] at h ⊢ <;> first | omega | constructor <;> omega

/-! The positive table. Two initial positions in each top row feed the
middle class.  Its eight displaced left inputs fill a prefix at the bottom. -/
def forward : S → S
  | top (i,0) => mid (cell i false)
  | top (i,1) => mid (cell i true)
  | top (i,n+2) => top (i,n)
  | mid zero => mid zero
  | mid (cell i a) => bot (2*i.val + a.toNat)
  | bot n => bot (n+8)

def back : S → S
  | top (i,n) => top (i,n+2)
  | mid zero => mid zero
  | mid (cell i false) => top (i,0)
  | mid (cell i true) => top (i,1)
  | bot 0 => mid (cell 0 false)
  | bot 1 => mid (cell 0 true)
  | bot 2 => mid (cell 1 false)
  | bot 3 => mid (cell 1 true)
  | bot 4 => mid (cell 2 false)
  | bot 5 => mid (cell 2 true)
  | bot 6 => mid (cell 3 false)
  | bot 7 => mid (cell 3 true)
  | bot (n+8) => bot n

theorem backForward (x : S) : back (forward x) = x := by
  rcases x with ⟨i,n⟩ | (_|⟨⟨i,h⟩,a⟩) | n
  · match n with
    | 0 | 1 | _+2 => rfl
  · rfl
  · have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> cases a <;> rfl
  · rfl

theorem forwardBack (x : S) : forward (back x) = x := by
  rcases x with ⟨i,n⟩ | (_|⟨i,_|_⟩) | n <;> try rfl
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

theorem forwardBij : Function.Bijective forward := by
  refine ⟨?_,fun y => ⟨back y,forwardBack y⟩⟩
  intro x y h
  exact (backForward x).symm.trans ((congrArg back h).trans (backForward y))

theorem output (x : S) : op id x (forward x) = forward x := by
  rcases x with ⟨i,n⟩ | (_|⟨i,a⟩) | n <;> try rfl
  match n with
  | 0 | 1 | _+2 => rfl

theorem positive : HasCM (op id) := by
  refine ⟨forward,forwardBij,?_⟩
  rw [show (fun x => op id x (forward x)) = forward from funext output]
  exact forwardBij

/-! The negative table.  At each of three first coordinates, the two
outputs force use of both left inputs.  Their true-labelled inputs compete
for the same two right inputs. -/
def bad (_ : Fin 4) : Fin 4 := 3

theorem badConstant (p : T) :
    down bad p = cell 3 false ∧ rees (down bad p) (down bad p) = down bad p :=
  ⟨rfl,rfl⟩

theorem forced (i : Fin 4) (hi : i ≠ 3) (a : Bool) (x y : S)
    (h : op bad x y = mid (cell i a)) :
    x = mid (cell i false) ∨ (x = mid (cell i true) ∧ ∃ b, y = mid (cell 0 b)) := by
  rcases x with p|(_|⟨j,_|_⟩)|n <;> rcases y with q|(_|⟨k,b⟩)|m <;>
    simp [op,down,rees,bad,Ne.symm hi] at h
  · exact .inl (by rw [h.1])
  · exact .inl (by rw [h.1])
  · by_cases hz : k = 0
    · simp [hz] at h
      exact .inr ⟨by rw [h.1],b,by rw [hz]⟩
    · simp [hz] at h

theorem competition {f : S → S} (h : Function.Surjective (fun x => op bad x (f x)))
    (i : Fin 4) (hi : i ≠ 3) : ∃ b, f (mid (cell i true)) = mid (cell 0 b) := by
  obtain ⟨x,hx⟩ := h (mid (cell i false))
  obtain ⟨y,hy⟩ := h (mid (cell i true))
  rcases forced i hi false x (f x) hx with rfl|⟨rfl,u⟩
  · rcases forced i hi true y (f y) hy with rfl|⟨rfl,v⟩
    · exact False.elim (Bool.false_ne_true ((cell.inj (mid.inj (hx.symm.trans hy))).2))
    · exact v
  · exact u

theorem negative : ¬ HasCM (op bad) := by
  rintro ⟨f,hf,h⟩
  obtain ⟨a,ha⟩ := competition h.2 0 (by decide +kernel)
  obtain ⟨b,hb⟩ := competition h.2 1 (by decide +kernel)
  obtain ⟨c,hc⟩ := competition h.2 2 (by decide +kernel)
  have : a = b ∨ a = c ∨ b = c := by cases a <;> cases b <;> cases c <;> simp
  rcases this with rfl|rfl|rfl
  · have h' := hf.1 (ha.trans hb.symm)
    simp at h'
  · have h' := hf.1 (ha.trans hc.symm)
    simp at h'
  · have h' := hf.1 (hb.trans hc.symm)
    simp at h'

end Small
