import Core
import Tight

namespace Bi.Weave
open Lift Lift.S Layers
open scoped Classical

variable {G : Type}

abbrev Net (G : Type) := S G → S G → S G → Prop
def L (r : Net G) (a : S G) := ∃ b z, r a b z
def R (r : Net G) (b : S G) := ∃ a z, r a b z
def O (r : Net G) (z : S G) := ∃ a b, r a b z
def Ext (r s : Net G) := ∀ ⦃a b z⦄, r a b z → s a b z
def ht : S G → Nat
  | mid i _ m => max i m
  | top i u v => tn (i,u,v)
  | bot .. => 0
def Legal (W : T → Prop) (a : S G) := ∀ t, a = useTop t → W t
def Mid (z : S G) := ∃ i g m, z = mid i g m
def put (r : Net G) (a b z : S G) : Net G :=
  fun x y w => r x y w ∨ x = a ∧ y = b ∧ w = z

structure Good (p : S G → S G → S G) (W : T → Prop) (r : Net G) : Prop where
  bd : ∃ n, ∀ ⦃a b z⦄, r a b z → ht a ≤ n ∧ ht b ≤ n ∧ ht z ≤ n
  ok : ∀ ⦃a b z⦄, r a b z → Legal W a ∧ Legal W b ∧ Mid z ∧ p a b = z
  li : ∀ ⦃a b z c w⦄, r a b z → r a c w → z = w
  ri : ∀ ⦃a b z c w⦄, r a b z → r c b w → z = w
  oi : ∀ ⦃a b z c d⦄, r a b z → r c d z → a = c ∧ b = d

variable {W : T → Prop} {p : S G → S G → S G} {r s : Net G} {a b z : S G}

theorem lm {i g m} : Legal W (mid i (g : G) m) := by
  intro t e
  cases e

theorem ltTop {t} (w : W t) : Legal W (useTop t : S G) := by
  intro u e
  exact useTopInj e ▸ w

theorem fresh (v : Good p W r) : ∃ n, ∀ a, n < ht a → ¬ L r a ∧ ¬ R r a ∧ ¬ O r a := by
  obtain ⟨n,h⟩ := v.bd
  exact ⟨n,fun _ lt => ⟨fun ⟨_,_,e⟩ => Nat.not_lt_of_ge (h e).1 lt,
    fun ⟨_,_,e⟩ => Nat.not_lt_of_ge (h e).2.1 lt,
    fun ⟨_,_,e⟩ => Nat.not_lt_of_ge (h e).2.2 lt⟩⟩

theorem insert (v : Good p W r) (la : Legal W a) (lb : Legal W b) (mz : Mid z)
    (eq : p a b = z) (al : ¬ L r a) (br : ¬ R r b) (zo : ¬ O r z) :
    Good p W (put r a b z) := by
  constructor
  · obtain ⟨n,h⟩ := v.bd
    refine ⟨n+ht a+ht b+ht z,?_⟩
    rintro _ _ _ (u|⟨rfl,rfl,rfl⟩)
    · have := h u
      omega
    · omega
  · rintro _ _ _ (u|⟨rfl,rfl,rfl⟩)
    · exact v.ok u
    · exact ⟨la,lb,mz,eq⟩
  · rintro _ _ _ _ _ (u|⟨rfl,rfl,rfl⟩) (k|⟨ka,kb,kz⟩) <;> subst_vars
    · exact v.li u k
    · exact (al ⟨_,_,u⟩).elim
    · exact (al ⟨_,_,k⟩).elim
    · rfl
  · rintro _ _ _ _ _ (u|⟨rfl,rfl,rfl⟩) (k|⟨ka,kb,kz⟩) <;> subst_vars
    · exact v.ri u k
    · exact (br ⟨_,_,u⟩).elim
    · exact (br ⟨_,_,k⟩).elim
    · rfl
  · rintro _ _ _ _ _ (u|⟨rfl,rfl,rfl⟩) (k|⟨ka,kb,kz⟩) <;> subst_vars
    · exact v.oi u k
    · exact (zo ⟨_,_,u⟩).elim
    · exact (zo ⟨_,_,k⟩).elim
    · exact ⟨rfl,rfl⟩

theorem oldL {x} : L (put r a b z) x → L r x ∨ x = a := by
  rintro ⟨_,_,h|h⟩
  · exact .inl ⟨_,_,h⟩
  · exact .inr h.1

theorem oldR {x} : R (put r a b z) x → R r x ∨ x = b := by
  rintro ⟨_,_,h|h⟩
  · exact .inl ⟨_,_,h⟩
  · exact .inr h.2.1

theorem pending {x} (h : ¬ O (put r a b z) x) : ¬ O r x ∧ x ≠ z :=
  ⟨fun ⟨_,_,e⟩ => h ⟨_,_,.inl e⟩,fun e => h ⟨_,_,.inr ⟨rfl,rfl,e⟩⟩⟩

theorem grows : Ext r (put r a b z) := fun _ _ _ e => .inl e
theorem added : put r a b z a b z := .inr ⟨rfl,rfl,rfl⟩

def Can (p : S G → S G → S G) (W : T → Prop) (inv : Net G → Prop)
    (r : Net G) (Q : Net G → Prop) :=
  ∃ s, Good p W s ∧ inv s ∧ Ext r s ∧ Q s

theorem done {inv Q : Net G → Prop} (v : Good p W r) (h : inv r) (e : Q r) :
    Can p W inv r Q := ⟨r,v,h,fun _ _ _ t => t,e⟩

end Bi.Weave
