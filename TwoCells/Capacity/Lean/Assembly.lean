import Capacity
import Routing
import Spread

namespace Grid
open S Layers
open scoped Classical
noncomputable section

variable {P : Nat → Nat → Prop} {a : Nat → Nat} {b : Nat → Nat → Nat}

/-- Only i and j both in the image permit the uniform top assignment. -/
def Need (a : Nat → Nat) (i j : Nat) : Prop := Miss a i ∨ Miss a j

def Plan (P : Nat → Nat → Prop) (a : Nat → Nat) : Prop :=
  ∃ π w : Nat → Nat → Nat, (∀ m, Function.Bijective (π m)) ∧
    (∀ i m n, Need a i (π m i) → Need a i (π n i) → w i m = w i n → m = n) ∧
    (∀ i m, Need a i (π m i) → P (w i m) (π m i))

theorem increasing {g : Nat → Nat} (h : ∀ n, g n < g (n+1)) : Function.Injective g := by
  have lt (i j : Nat) (z : i < j) : g i < g j := by
    induction z with
    | refl => exact h _
    | step _ ih => exact Nat.lt_trans ih (h _)
  intro i j e
  exact Nat.le_antisymm (Nat.le_of_not_lt fun u => Nat.ne_of_lt (lt _ _ u) e.symm)
    (Nat.le_of_not_lt fun u => Nat.ne_of_lt (lt _ _ u) e)

theorem pick {j : Nat} (h : Deep P j) :
    ∃ g : Nat → Nat, Function.Injective g ∧ ∀ m, P (g m) j := by
  let g := Nat.rec (motive := fun _ => Nat) (h 0).choose (fun _ l => (h l).choose)
  refine ⟨g,increasing (fun n => (h (g n)).choose_spec.1),?_⟩
  intro n
  cases n with
  | zero => exact (h 0).choose_spec.2
  | succ m => exact (h (g m)).choose_spec.2

theorem makePlan (h : Support P) (d : Capacity P a) : Plan P a := by
  by_cases wide : Wide P
  · obtain ⟨θ,w,bij,inj,p⟩ := Route.infiniteRoute h.cols wide
    exact ⟨θ,w,bij,fun i _ _ _ _ e => inj i e,fun i m _ => p i m⟩
  obtain ⟨π,hπ,dπ⟩ := d.resolve_left wide
  obtain ⟨q,bq,fix,rare⟩ := spread P a wide π hπ dπ
  have u (i) : ∃ g : Nat → Nat,
      (∀ m n, Need a i (q m i) → Need a i (q n i) → g m = g n → m = n) ∧
      ∀ m, Need a i (q m i) → P (g m) (q m i) := by
    by_cases t : Miss a i
    · obtain ⟨g,hg,v⟩ := pick (dπ i t)
      exact ⟨g,fun _ _ _ _ e => hg e,fun m _ => by rw [fix i m t]; exact v m⟩
    · exact ⟨fun m => (h.cols (q m i)).choose,
        fun m n v z _ => rare i m n t (v.resolve_left t) (z.resolve_left t),
        fun m _ => (h.cols (q m i)).choose_spec⟩
  exact ⟨q,fun i => (u i).choose,bq,
      fun i => (u i).choose_spec.1,fun i => (u i).choose_spec.2⟩

def request (a : Nat → Nat) (π w : Nat → Nat → Nat) (i m : Nat) : S :=
  if h : ¬ Need a i (π m i) then
    top (Classical.byContradiction (fun u => h (.inl u)) : ∃ t, a t = i).choose m 0
  else mid i (w i m)

theorem requestInj {π w : Nat → Nat → Nat}
    (hw : ∀ i m n, Need a i (π m i) → Need a i (π n i) → w i m = w i n → m = n)
    {i m j n : Nat} (e : request a π w i m = request a π w j n) :
    i = j ∧ m = n := by
  unfold request at e
  split at e <;> split at e
  · rename_i h k
    have hi : ∃ t, a t = i := Classical.byContradiction (fun u => h (.inl u))
    have hj : ∃ t, a t = j := Classical.byContradiction (fun u => k (.inl u))
    obtain ⟨s,t,_⟩ := top.inj e
    exact ⟨hi.choose_spec.symm.trans ((congrArg a s).trans hj.choose_spec),t⟩
  · cases e
  · cases e
  · rename_i h k
    obtain ⟨rfl,v⟩ := mid.inj e
    exact ⟨rfl,hw _ _ _ (Classical.byContradiction h) (Classical.byContradiction k) v⟩

def Used (r : Nat → Nat → S) (x : S) : Prop := ∃ i m, r i m = x

def left (r : Nat → Nat → S) : S → S
  | top t m n => top t m (if Used r (top t m 0) then n+1 else n)
  | mid i m => r i m
  | bot i l n =>
    if Used r (mid i l) then bot i l n else
      if n = 0 then mid i l else bot i l (n-1)

theorem spareTop {r : Nat → Nat → S}
    (shape : ∀ i m, (∃ t, r i m = top t m 0) ∨ ∃ l, r i m = mid i l)
    (t m n : Nat) : ¬ Used r (left r (top t m n)) := by
  rintro ⟨i,q,e⟩
  have h : Used r (left r (top t m n)) := ⟨i,q,e⟩
  rcases shape i q with ⟨u,b⟩|⟨l,b⟩ <;> simp only [left] at e h <;> grind

theorem spareBot {r : Nat → Nat → S}
    (shape : ∀ i m, (∃ t, r i m = top t m 0) ∨ ∃ l, r i m = mid i l)
    (i l n : Nat) : ¬ Used r (left r (bot i l n)) := by
  rintro ⟨j,q,e⟩
  have h : Used r (left r (bot i l n)) := ⟨j,q,e⟩
  rcases shape j q with ⟨u,b⟩|⟨p,b⟩ <;> simp only [left] at e h <;> grind

theorem leftBij {r : Nat → Nat → S}
    (shape : ∀ i m, (∃ t, r i m = top t m 0) ∨ ∃ l, r i m = mid i l)
    (inj : ∀ {i m j n}, r i m = r j n → i = j ∧ m = n) :
    Function.Bijective (left r) := by
  constructor
  · have u (i m) : Used r (left r (mid i m)) := ⟨i,m,rfl⟩
    intro x y e
    cases x <;> cases y
    · simp only [left] at e; grind
    · exact False.elim (spareTop shape _ _ _ (e.symm ▸ u _ _))
    · simp only [left] at e; grind
    · exact False.elim (spareTop shape _ _ _ (e ▸ u _ _))
    · exact S.mid.injEq _ _ _ _ |>.mpr (inj e)
    · exact False.elim (spareBot shape _ _ _ (e ▸ u _ _))
    · simp only [left] at e; grind
    · exact False.elim (spareBot shape _ _ _ (e.symm ▸ u _ _))
    · simp only [left] at e; grind
  · intro x
    cases x with
    | top t m n =>
      by_cases z : Used r (top t m 0)
      · cases n with
        | zero =>
          obtain ⟨i,l,e⟩ := z
          exact ⟨mid i l,e⟩
        | succ n => exact ⟨top t m n,by simp [left,z]⟩
      · exact ⟨top t m n,by simp [left,z]⟩
    | mid i l =>
      by_cases z : Used r (mid i l)
      · obtain ⟨j,m,e⟩ := z
        exact ⟨mid j m,e⟩
      · exact ⟨bot i l 0,by simp [left,z]⟩
    | bot i l n =>
      by_cases z : Used r (mid i l)
      · exact ⟨bot i l n,by simp [left,z]⟩
      · exact ⟨bot i l (n+1),by simp [left,z]⟩

def right (π : Nat → Nat → Nat) : S → S
  | top t m n => top t m n
  | mid i m => mid (π m i) m
  | bot i l n => bot i l n

theorem rightBij {π : Nat → Nat → Nat} (h : ∀ m, Function.Bijective (π m)) :
    Function.Bijective (right π) := by
  constructor
  · intro x y e
    cases x <;> cases y <;> simp [right] at e ⊢ <;> try assumption
    obtain ⟨u,rfl⟩ := e
    exact ⟨(h _).1 u,rfl⟩
  · intro x
    cases x with
    | top t m n => exact ⟨top t m n,rfl⟩
    | mid i m =>
      obtain ⟨j,e⟩ := (h m).2 i
      exact ⟨mid j m,by simp [right,e]⟩
    | bot i l n => exact ⟨bot i l n,rfl⟩

theorem assemble {X : Type} {mul : X → X → X} {L R : X → X}
    (hl : Function.Bijective L) (hr : Function.Bijective R)
    (e : ∀ z, mul (L z) (R z) = z) : HasCM mul := by
  let g : X → X := fun x => (hl.2 x).choose
  have lg (x) : L (g x) = x := (hl.2 x).choose_spec
  have gl (x) : g (L x) = x := hl.1 (lg _)
  have bij : Function.Bijective g :=
    ⟨fun {x y} u => (lg x).symm.trans ((congrArg L u).trans (lg y)), fun x => ⟨L x,gl x⟩⟩
  refine ⟨fun x => R (g x),⟨fun {_ _} u => bij.1 (hr.1 u),?_⟩,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := hr.2 x
    exact ⟨L y,congrArg R (gl _)⟩
  · have eq : (fun x => mul x (R (g x))) = g := by
      funext x
      exact (congrArg (fun t => mul t (R (g x))) (lg x).symm).trans (e _)
    rw [eq]
    exact bij

theorem sufficient (c : Linked P a b) (d : Plan P a) : HasCM (op P a b) := by
  obtain ⟨π,w,hπ,hw,p⟩ := d
  have shape (i m) : (∃ t, request a π w i m = top t m 0) ∨ ∃ l, request a π w i m = mid i l := by
    unfold request
    split
    · exact .inl ⟨_,rfl⟩
    · exact .inr ⟨_,rfl⟩
  apply assemble (leftBij shape (requestInj hw)) (rightBij hπ)
  intro z
  cases z with
  | top t m n => rfl
  | mid i m =>
    change op P a b (request a π w i m) (mid (π m i) m) = _
    unfold request
    split
    · rename_i h
      have hi : ∃ t, a t = i := Classical.byContradiction (fun u => h (.inl u))
      have hj : ∃ t, a t = π m i := Classical.byContradiction (fun u => h (.inr u))
      have ok : P (b m 0) (π m i) := hj.choose_spec ▸ c m 0 hj.choose
      change op P a b (top hi.choose m 0) (mid (π m i) m) = mid i m
      simp [op,ok,hi.choose_spec]
    · rename_i h
      simp [op,p i m (Classical.byContradiction h)]
  | bot i l n =>
    have z (x : S) : op P a b x (bot i l n) = bot i l n := by cases x <;> rfl
    exact z _

theorem criterion (h : Support P) (c : Linked P a b) (om : Omits b) :
    HasCM (op P a b) ↔ Capacity P a :=
  ⟨necessary om,fun d => sufficient c (makePlan h d)⟩

end
end Grid
