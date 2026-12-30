import Joined
namespace Cell
open Bi Lift Layers
open scoped Classical
variable {U V : Type} {X X' : U → Prop} {Y : V → Prop} {p q : Nat}

def Sz (X : U → Prop) (p : Nat) :=
  ∃ L : List U, L.Nodup ∧ (∀ x, x ∈ L ↔ X x) ∧ L.length = p

def MonoOn (X : U → Prop) (f : U → V) :=
  ∀ u v, X u → X v → f u = f v → u = v

def Into (X : U → Prop) (Y : V → Prop) (f : U → V) :=
  (∀ u, X u → Y (f u)) ∧ MonoOn X f

def img (X : U → Prop) (f : U → V) (v : V) := ∃ u, X u ∧ f u = v

theorem Sz.rel (a : Sz X p) (e : ∀ x, X x ↔ X' x) : Sz X' p := by
  obtain ⟨L,d,m,h⟩ := a
  exact ⟨L,d,fun x => (m x).trans (e x),h⟩

theorem Sz.sub (a : Sz X p) (b : Sz X' q) (s : ∀ x, X x → X' x) : p ≤ q := by
  obtain ⟨L,d,m,rfl⟩ := a
  obtain ⟨K,_,n,rfl⟩ := b
  exact d.length_le_of_subset (fun {x} u => (n x).mpr (s x ((m x).mp u)))

theorem Sz.eq (a : Sz X p) (b : Sz X q) : p = q :=
  Nat.le_antisymm (a.sub b fun _ => id) (b.sub a fun _ => id)

theorem Sz.pos (a : Sz X p) {x} (h : X x) : 0 < p := by
  obtain ⟨L,_,m,rfl⟩ := a
  exact List.length_pos_of_mem ((m _).mpr h)

theorem Sz.one (a : Sz X p) (hp : 0 < p) : ∃ x, X x := by
  obtain ⟨L,_,m,rfl⟩ := a
  cases L with
  | nil => exact False.elim (by simp at hp)
  | cons x t => exact ⟨x,(m x).mp List.mem_cons_self⟩

theorem Sz.part (a : Sz X p) (F : U → Prop) :
    ∃ r s, Sz (fun i => X i ∧ F i) r ∧ Sz (fun i => X i ∧ ¬ F i) s ∧ r+s=p := by
  obtain ⟨L,d,m,rfl⟩ := a
  let f := fun x => decide (F x)
  refine ⟨_,_,⟨_,d.filter f,?_,rfl⟩,⟨_,d.filter (fun x => !f x),?_,rfl⟩,?_⟩
  · intro i; simp [f,m]
  · intro i; simp [f,m]
  simpa only [List.length_append] using (List.filter_append_perm f L).length_eq

theorem Sz.rest (a : Sz X p) (b : Sz X' q) (s : ∀ i, X' i → X i) :
    Sz (fun i => X i ∧ ¬ X' i) (p-q) := by
  obtain ⟨r,t,u,v,h⟩ := a.part X'
  have z := u.eq (b.rel fun i => ⟨fun w => ⟨s i w,w⟩,And.right⟩)
  rwa [show p-q=t by omega]

theorem Sz.someSub (a : Sz X p) (s : ∀ x, X' x → X x) : ∃ k, Sz X' k := by
  obtain ⟨r,_,u,_⟩ := a.part X'
  exact ⟨r,u.rel fun i => ⟨And.right,fun w => ⟨s i w,w⟩⟩⟩

theorem Sz.join (a : Sz X p) (b : Sz X' q) (s : ∀ i, X i → X' i → False) :
    Sz (fun i => X i ∨ X' i) (p+q) := by
  obtain ⟨L,d,m,rfl⟩ := a
  obtain ⟨K,e,n,rfl⟩ := b
  refine ⟨L++K,List.nodup_append.mpr ⟨d,e,?_⟩,?_,List.length_append⟩
  · rintro i z _ w rfl
    exact s _ ((m _).mp z) ((n _).mp w)
  intro i; simp only [List.mem_append,m,n]

theorem Sz.extra (a : Sz X p) (i : U) (u : ¬ X i) : Sz (fun j => X j ∨ j=i) (p+1) :=
  a.join ⟨[i],by simp,fun j => by simp,rfl⟩ (fun _ x e => u (e ▸ x))

theorem Sz.empty : Sz (fun _ : U => False) 0 := ⟨[],by simp,fun _ => by simp,rfl⟩

theorem Sz.range (p : Nat) : Sz (fun i => i < p) p :=
  ⟨List.range p,List.nodup_range,fun _ => List.mem_range,List.length_range⟩

theorem Sz.map (a : Sz X p) {f : U → V} (h : MonoOn X f) : Sz (img X f) p := by
  obtain ⟨L,d,m,rfl⟩ := a
  refine ⟨L.map f,List.pairwise_map.mpr ?_,?_,List.length_map _⟩
  · exact List.Pairwise.imp_of_mem
      (fun {_ _} u v ne e => ne (h _ _ ((m _).mp u) ((m _).mp v) e)) d
  intro v; simp only [List.mem_map,img,m]

theorem Sz.compare (a : Sz X p) (b : Sz Y q) {f : U → V} (h : Into X Y f) : p ≤ q :=
  (a.map h.2).sub b (by rintro _ ⟨i,d,rfl⟩; exact h.1 i d)

theorem Sz.embed [Inhabited V] (a : Sz X p) (b : Sz Y q) (le : p ≤ q) :
    ∃ f, Into X Y f := by
  obtain ⟨L,_,m,rfl⟩ := a
  obtain ⟨K,e,n,rfl⟩ := b
  let f := fun x => if h : L.idxOf x < K.length then K[L.idxOf x] else default
  have lt (x) (u : X x) := List.idxOf_lt_length_of_mem ((m x).mpr u)
  have eq (x) (u : X x) : f x = K[L.idxOf x]'(Nat.lt_of_lt_of_le (lt x u) le) :=
    dite_eq_left _
  refine ⟨f,fun x u => ?_,fun x y u v w => ?_⟩
  · rw [eq x u]; exact (n _).mp (List.getElem_mem _)
  rw [eq x u,eq y v] at w
  have z := e.eq_of_getElem_eq _ _ w
  exact (List.getElem_idxOf (lt x u)).symm.trans
    ((show L[L.idxOf x]'(lt x u) = L[L.idxOf y]'(lt y v) by simp only [z]).trans
      (List.getElem_idxOf (lt y v)))

theorem Sz.rect (a : Sz X p) (b : Sz Y q) :
    Sz (fun z : U × V => X z.1 ∧ Y z.2) (p*q) := by
  obtain ⟨L,d,m,rfl⟩ := a
  induction L generalizing X with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact Sz.empty.rel (by intro z; simp [← m])
  | cons x l ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp d
    have r := ih v (X := fun i => i ∈ l) (fun _ => Iff.rfl)
    have t := b.map (f := fun i => (x,i)) (fun _ _ _ _ h => (Prod.mk.inj h).2)
    rw [List.length_cons,Nat.succ_mul]
    refine (r.join t ?_).rel ?_
    · rintro _ ⟨z,_⟩ ⟨y,_,rfl⟩; exact u z
    rintro ⟨i,j⟩
    simp only [← m,List.mem_cons,img,Prod.mk.injEq]
    grind

theorem sizeNat {X : Nat → Prop} (h : Bdd X) : ∃ n, Sz X n := by
  obtain ⟨L,d,m⟩ := Count.enumerate h
  exact ⟨_,L,d,m,rfl⟩

theorem Sz.bound {X : Nat → Prop} (a : Sz X p) : Bdd X := by
  obtain ⟨L,d,m,h⟩ := a
  refine ⟨L.sum,fun i u => ?_⟩
  have v := (m i).mpr u
  clear m d h
  induction L with
  | nil => simp at v
  | cons j t ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp v with rfl|w
    · omega
    have := ih w; omega

theorem labels (G : Type) [Numbered G] : Sz (fun _ : G => True) (Numbered.size G) := by
  let d := fun t : Fin (Numbered.size G) => (Numbered.bij (G := G)).2 t |>.choose
  have de (t) : Numbered.index (d t) = t := (Numbered.bij (G := G) |>.2 t).choose_spec
  refine ⟨(List.finRange (Numbered.size G)).map d,List.Pairwise.map d
    (fun _ _ ne eq => ne ((de _).symm.trans ((congrArg Numbered.index eq).trans (de _))))
    (List.nodup_finRange _),fun g => ⟨fun _ => trivial,fun _ => ?_⟩,by simp⟩
  exact List.mem_map.mpr ⟨Numbered.index g,List.mem_finRange _,Numbered.bij.1 (de _)⟩
end Cell
