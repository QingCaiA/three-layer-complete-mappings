import Local
import Improved
open Function Finset SumFive
namespace Repair
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 15000
noncomputable def pairs : ℕ := 0x5744941d5f40d2231d654202d3188f4a920490525809e5361364e619bd6f139f56b815909c08426896c1a0cc718da0506487640827dc8627c8d264ce6a14a9b8e5828f830d23
noncomputable def dupMark : ℕ := 0x20002000000400000000000000080000000400000000000920000000000020000000120000000000040000000010000008000000010000000000801000000008000020010040020a020800024000
noncomputable def idx : ℕ := 0x1c34324906c625d0cd0000936a2491ca4380605ddc67c400068b51a5b21558a66e603a0f94ac2a24d465b1a31f22145df878800341e60d23f360197d041918000a0b66761109e4f00143261496e46725226749db65c750e9897411d0920d88a1647186508b9135715a443404530013d4cde16720c5a00072958645216150f7045c9590e762442763e0614b67e410008a5e417370060963a2fdb198a3220e2a935bb2884a160000e4a92f528085811ddfe300172cd1f8dc005fc0034dbe014001757b4023b90032515136f10b345517cd535500c19a18179402943700dfa4c119409cc974b8000f72dd67504c5058236d815804ae0520697dc75566d3502e87e081e1378b4ac9b1ed1ecbc511ff0be48460e1571800020e32d5e04cc17f0e96d5967514c1da097444b0f1a4232271212e04e524f9e0978578cdea3ec46715870020f754004d9c40b1820d80a60c804ca578a07e205f95d4f1194123481104639221cd8d47f001888bc595e80d5f4970f4845a83b4486a9a49c414dd35c2274c387c8a71c08922c9594c92098004287453d2c5cdbd2b5ce04010320e3725ac8f49a310f50000077c7a4b56d7b947100427221246ddd78d5711d8486c301692f879768ac2b16c1c5980f18e0281cbe5ca2c3aa6599e0333cde468b06561447a4b63559185fb07d9a038f663e4549e58419ab90dad86a3472c3e244e773e0028d6e0057e00259115ec7ac6f2acdb6307226df05680d9c22e1ad044e53b440fc590004a4ee3901d2a91663a3c2be6b3d0d9080186800056d70309d75ac96558b22a12694400854e2031d679050238ef0018b521e90100b2ea503fc00281ef548564c5de58dda1e5c279d25956233ae4c3ce5a6a4004f2197960b69a5c8724e02994150513e935648686de290a4ec1314e355dc3f8f2078bb3c00f0264a1b9117a1b06fc00330e6540ed434081921d67a6a13c1469daa8e007695784fd98240c902db48c534328b401a170c57c1b1a20147d011af764168c2662141b00cdf584b117c6d009626ea250fd1429a64811387d99935873684a13f40700663020007f44495109009b84540e881b34e8120d400
noncomputable def dv : ℕ := 0x9b65d90a03789b36c1ad5f55c5652a410eb3209f2507317450118390cc310a4230440e

theorem duplicates (x : M) : x ∈ inside ↔ ∃ y, y≠x ∧ y+f y=x+f x := by
  have h : test (fun i =>
    let x := vec i
    let z := num (sumT x)
    let j := rd nameA i
    if bit dupMark z then decide (j<56) && (row j == x)
    else rd idx z == num x) = true := by decide +kernel
  constructor
  · have k : (List.range 56).all (fun i =>
      let t := vec (rd pairs i)
      (num t != num (row i)) && (sumT t == sumT (row i)))=true := by decide +kernel
    intro m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    have v := List.all_eq_true.mp k i.val (List.mem_range.mpr i.isLt)
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at v
    exact ⟨mat (vec (rd pairs i)),fun e => v.1 (congrArg code e),(LeftInverse.injective undo) v.2⟩
  rintro ⟨y,n,e⟩
  have info (i : M) :
      (if bit dupMark (code (plus i)) then decide (rd nameA (code i)<56) &&
        (row (rd nameA (code i)) == en i) else rd idx (code (plus i)) == code i) = true := by
    have r := spec h (digits (en i)).1
    rw [(digits (en i)).2] at r
    exact r
  have a := info x
  have b := info y
  change plus y=plus x at e
  rw [e] at b
  split at a
  · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at a
    exact mem_image.mpr ⟨⟨_,a.1⟩,mem_univ _,(congrArg mat a.2).trans (undo x)⟩
  rw [if_neg (by assumption)] at b
  exact (n (code_inj ((beq_iff_eq.mp b).symm.trans (beq_iff_eq.mp a)))).elim

noncomputable def changed (F : M → M) := (univ : Finset M).filter fun x => F x ≠ f x
theorem distance (F : M → M) (a : Bijective F) (b : Bijective (fun x => x*F x))
    (c : Bijective (fun x => x+F x)) : 34 ≤ (changed F).card := by
  let R := inside.filter (fun x => F x=f x)
  let L := (range 28).image (fun i => mat (vec (rd dv i)))
  have z : (List.range 56).all (fun i =>
    let v := sumT (row i)
    let j := rd idx (num v)
    decide (j<28) && (vec (rd dv j)==v))=true := by decide +kernel
  have cover : R.image (fun x => x+F x) ⊆ L := by
    intro y m
    obtain ⟨x,h,rfl⟩ := mem_image.mp m
    obtain ⟨i,rfl'⟩ := mem_filter.mp h
    rw [rfl']
    obtain ⟨j,_,rfl⟩ := mem_image.mp i
    have v := List.all_eq_true.mp z j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
    exact mem_image.mpr ⟨_,mem_range.mpr v.1,(LeftInverse.injective undo) v.2⟩
  have ha := (card_le_card cover).trans (card_image_le.trans (le_of_eq (card_range 28)))
  rw [card_image_of_injective _ c.1] at ha
  have hb := (lower F a b c).2
  have eq : changed F = (inside \ R) ∪ outside F := by
    ext x
    simp [changed,R,outside]
    tauto
  have dis : Disjoint (inside \ R) (outside F) := by
    exact disjoint_left.mpr fun _ u v => (mem_filter.mp v).2.1 (mem_sdiff.mp u).1
  have sub : inside ⊆ (inside \ R) ∪ R := by
    intro x m
    by_cases v : x ∈ R
    · exact mem_union.mpr (.inr v)
    exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨m,v⟩))
  have aux := (card_le_card sub).trans (card_union_le _ _)
  rw [size] at aux
  rw [eq,card_union_of_disjoint dis]
  unfold outside at *
  omega

theorem localAnswer :
    (∀ F : M → M, (lock F ∧ Bijective F ∧ Bijective (fun x => x*F x)) ↔ F=f ∨ F=alt) ∧
    alt ≠ f ∧ (univ.image (fun X => X+f X)).card=597 ∧
    (∀ F : M → M, lock F → Bijective F → Bijective (fun x => x*F x) →
      (univ.image (fun x => x+F x)).card ≤ 597) :=
  ⟨local_iff,altNe,count,sharp⟩

#print axioms duplicates
#print axioms distance
#print axioms localAnswer
#print axioms Improved.achieved
#print axioms Joint.shortest
#print axioms Joint.join
#print axioms Joint.charge
end
end Repair
