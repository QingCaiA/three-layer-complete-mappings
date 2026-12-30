import Uniform
namespace Cell
open Bi Lift Layers
open scoped Classical

def stripped (E : Prop) (c l j : Nat) := l=0 ∨ j=0 ∨ (E ∧ l=c ∧ j=c)
def folds (n : Nat) : Act Unit where
  dom _ _ := True
  ran _ _ := True
  a _ j := if j=2 then n else j
  b _ l := if 2≤l ∧ l<n then n else l
  u _ _ := ()
  v _ _ := ()

def baseAxis (i : Nat) := i=0
theorem sing : Sz baseAxis 1 := ⟨[0],by simp,by simp [baseAxis],rfl⟩

theorem folded {n c : Nat} (hn : 4 ≤ n) (hc : c=1 ∨ c=2) (E : Prop) :
    Law (stripped E c) (unitQ Unit) (folds n) := by
  constructor
  · intros; exact ⟨fun _ => ⟨trivial,trivial⟩,fun _ => trivial⟩
  · intro t s j _; refine ⟨?_,rfl⟩
    simp only [folds]; split <;> simp_all <;> omega
  · intros; exact ⟨fun _ => ⟨trivial,trivial⟩,fun _ => trivial⟩
  · intro t s l _; refine ⟨?_,rfl⟩
    simp only [folds]; split <;> simp_all
  · intro t l j
    simp only [folds,stripped,true_and]
    split <;> split <;> grind
  intros; rfl

theorem misses {n : Nat} (hn : 4 ≤ n) :
    Sz (U (folds n) baseAxis) 1 ∧ Sz (V (folds n) baseAxis) (n-2) := by
  have left (i) : Hit (folds n) i ↔ i≠2 := by
    constructor
    · rintro ⟨t,j,_,rfl⟩; simp only [folds]; split <;> omega
    intro e; exact ⟨(0,0,0),i,trivial,by simp [folds,e]⟩
  have right (i) : EndHit (folds n) i ↔ i<2 ∨ n≤i := by
    constructor
    · rintro ⟨t,j,_,rfl⟩; simp only [folds]; split <;> omega
    intro e; exact ⟨(0,0,0),i,trivial,by simp only [folds]; split <;> omega⟩
  constructor
  · exact ⟨[2],by simp,fun i => by simp [U,baseAxis,left]; omega,rfl⟩
  have s := (Sz.range (n-2)).map (f := fun i => i+2) (fun _ _ _ _ h => Nat.add_right_cancel h)
  refine s.rel ?_
  intro i
  simp only [V,baseAxis,right,img]
  constructor
  · rintro ⟨j,p,rfl⟩; omega
  intro z; exact ⟨i-2,by omega,by omega⟩

theorem forecast {B : Type} [Numbered B] (o : B) {n c : Nat} (hn : 4 ≤ n) (hc : c=1 ∨ c=2)
    (E : Prop) : HasCM (Floor.mul o (stripped E c) (unitQ Unit) (folds n)) ↔
    n-2 ≤ 1 + (if E then (if c=1 then 1 else 2) else 0) := by
  have s : Shape (stripped E c) baseAxis baseAxis c c E :=
    ⟨by unfold baseAxis; omega,by unfold baseAxis; omega,fun _ _ => Iff.rfl⟩
  have u : Hit (folds n) c ↔ c=1 := by
    constructor
    · rintro ⟨_,j,_,e⟩; simp only [folds] at e; split at e <;> omega
    intro w; exact ⟨(0,0,0),c,trivial,by simp [w,folds]⟩
  have v : EndHit (folds n) c ↔ c=1 := by
    constructor
    · rintro ⟨_,l,_,e⟩; simp only [folds] at e; split at e <;> omega
    intro w; exact ⟨(0,0,0),c,trivial,by simp [w,folds]⟩
  rw [finiteCell o s sing sing (by decide) (by decide) (folded hn hc E) (fun _ => u.trans v.symm)
    (misses hn).1 (misses hn).2]
  simp only [Nat.one_mul,bonus,u,Nat.min_self]
  split <;> first | rfl | split <;> first | rfl | omega

theorem originalFlip {B : Type} [Numbered B] (o : B) :
    ¬ HasCM (Floor.mul o (stripped False 1) (unitQ Unit) (folds 4)) ∧
    HasCM (Floor.mul o (stripped True 1) (unitQ Unit) (folds 4)) := by
  rw [forecast o (by decide) (by decide),forecast o (by decide) (by decide)]
  simp

theorem relocatedFlip {B : Type} [Numbered B] (o : B) :
    ¬ HasCM (Floor.mul o (stripped True 1) (unitQ Unit) (folds 5)) ∧
    HasCM (Floor.mul o (stripped True 2) (unitQ Unit) (folds 5)) := by
  rw [forecast o (by decide) (by decide),forecast o (by decide) (by decide)]
  simp
end Cell
