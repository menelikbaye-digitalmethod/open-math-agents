import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Bitwise

-- Credit: @u6864035057-ai

open Finset
open scoped BigOperators

/-!
The A1 stage of Lam's order-ten search classifies the incidence between the six
five-secants and the nineteen points in the support. Only columns incident with
at least two five-secants need recording: the other columns are fixed up to
permutation by the six row sums and the number of support points.
The next hypothesis retains the complete incidence and support profile,
with the shared column masks restricted to one of the 66 representatives.
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R2

def H1 : Prop :=
  ∀ C : Fin 19 → Finset (Fin 6),
    (∀ i : Fin 6, (univ.filter fun j => i ∈ C j).card = 5) →
    (∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1) →
    let reps : List Nat := [0x201161668, 0x601161668, 0x1601161668, 0x11601161668, 0x1011601161668, 0x600161668, 0x1600161668, 0x100001600161668, 0x10600161668, 0x1010600161668, 0x100000600161668, 0x10200161668, 0x1010200161668, 0x100000200161668, 0x1010000161668, 0x100000000161668, 0x1000600061668, 0x10000600061668, 0x1001200061668, 0x100001200061668, 0x10000200061668, 0x1011000061668] ++
      [0x100001000061668, 0x610060668, 0x1210060668, 0x11210060668, 0x1011210060668, 0x11010060668, 0x1011010060668, 0x1000000600060668, 0x1011200060668, 0x100001200060668, 0x1000000200060668, 0x100201120668, 0x4100201120668, 0x11401120668, 0x1011401120668, 0x100401120668, 0x1100401120668, 0x4100001120668, 0x4010200120668, 0x4100200120668, 0x100001400120668, 0x1100400120668] ++
      [0x4100000120668, 0x4000210020668, 0x1011010020668, 0x4011010020668, 0x4001010020668, 0x2011001100668, 0x2100001100668, 0x10040201020268, 0x10010404020268, 0x2041001040268, 0x2041010040268, 0x2040010040268, 0x11401144228, 0x2011401144228, 0x2001401144228, 0x2000401144228, 0x100001400144228, 0x2010400144228, 0x1011440020228, 0x2400001140228, 0x2041010040228, 0x1024004201008]
    ∃ k ∈ reps, ∃ e : Equiv.Perm (Fin 6),
      ((univ.filter fun j => 2 ≤ (C j).card).image C) =
        ((univ.filter fun m : Fin 64 => k.testBit m.val).image fun m =>
          (univ.filter fun i : Fin 6 => m.val.testBit i.val).image e)

def H2 : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let k (S : Finset (Fin 111)) (l : Fin 111) := (S.filter fun p => incidence l p = true).card
    let n (S : Finset (Fin 111)) (j : Nat) := (Finset.univ.filter fun l => k S l = j).card
    let d (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) :=
      (Finset.univ.filter fun l => k S l = j ∧ incidence l p = true).card
    let profile (S : Finset (Fin 111)) := S.card = 19 ∧
      (∀ l, k S l = 1 ∨ k S l = 3 ∨ k S l = 5) ∧
      (n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6) ∧
      ∀ p, d S p 3 + 2*d S p 5 = if p∈S then 9 else 4
    ¬ ∃ S, profile S ∧
      ∃ (a : Fin 6 ↪ Fin 111) (s : Fin 19 ↪ Fin 111),
        (∀ i, k S (a i) = 5) ∧ (∀ j, s j ∈ S) ∧
        let C := fun j => univ.filter fun i => incidence (a i) (s j) = true
        let reps : List Nat := [0x201161668, 0x601161668, 0x1601161668, 0x11601161668, 0x1011601161668, 0x600161668, 0x1600161668, 0x100001600161668, 0x10600161668, 0x1010600161668, 0x100000600161668, 0x10200161668, 0x1010200161668, 0x100000200161668, 0x1010000161668, 0x100000000161668, 0x1000600061668, 0x10000600061668, 0x1001200061668, 0x100001200061668, 0x10000200061668, 0x1011000061668]
        ∃ k ∈ reps, ∃ e : Equiv.Perm (Fin 6),
          ((univ.filter fun j => 2 ≤ (C j).card).image C) =
            ((univ.filter fun m : Fin 64 => k.testBit m.val).image fun m =>
              (univ.filter fun i : Fin 6 => m.val.testBit i.val).image e)

def H3 : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let k (S : Finset (Fin 111)) (l : Fin 111) := (S.filter fun p => incidence l p = true).card
    let n (S : Finset (Fin 111)) (j : Nat) := (Finset.univ.filter fun l => k S l = j).card
    let d (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) :=
      (Finset.univ.filter fun l => k S l = j ∧ incidence l p = true).card
    let profile (S : Finset (Fin 111)) := S.card = 19 ∧
      (∀ l, k S l = 1 ∨ k S l = 3 ∨ k S l = 5) ∧
      (n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6) ∧
      ∀ p, d S p 3 + 2*d S p 5 = if p∈S then 9 else 4
    ¬ ∃ S, profile S ∧
      ∃ (a : Fin 6 ↪ Fin 111) (s : Fin 19 ↪ Fin 111),
        (∀ i, k S (a i) = 5) ∧ (∀ j, s j ∈ S) ∧
        let C := fun j => univ.filter fun i => incidence (a i) (s j) = true
        let reps : List Nat := [0x100001000061668, 0x610060668, 0x1210060668, 0x11210060668, 0x1011210060668, 0x11010060668, 0x1011010060668, 0x1000000600060668, 0x1011200060668, 0x100001200060668, 0x1000000200060668, 0x100201120668, 0x4100201120668, 0x11401120668, 0x1011401120668, 0x100401120668, 0x1100401120668, 0x4100001120668, 0x4010200120668, 0x4100200120668, 0x100001400120668, 0x1100400120668]
        ∃ k ∈ reps, ∃ e : Equiv.Perm (Fin 6),
          ((univ.filter fun j => 2 ≤ (C j).card).image C) =
            ((univ.filter fun m : Fin 64 => k.testBit m.val).image fun m =>
              (univ.filter fun i : Fin 6 => m.val.testBit i.val).image e)

def H4 : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let k (S : Finset (Fin 111)) (l : Fin 111) := (S.filter fun p => incidence l p = true).card
    let n (S : Finset (Fin 111)) (j : Nat) := (Finset.univ.filter fun l => k S l = j).card
    let d (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) :=
      (Finset.univ.filter fun l => k S l = j ∧ incidence l p = true).card
    let profile (S : Finset (Fin 111)) := S.card = 19 ∧
      (∀ l, k S l = 1 ∨ k S l = 3 ∨ k S l = 5) ∧
      (n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6) ∧
      ∀ p, d S p 3 + 2*d S p 5 = if p∈S then 9 else 4
    ¬ ∃ S, profile S ∧
      ∃ (a : Fin 6 ↪ Fin 111) (s : Fin 19 ↪ Fin 111),
        (∀ i, k S (a i) = 5) ∧ (∀ j, s j ∈ S) ∧
        let C := fun j => univ.filter fun i => incidence (a i) (s j) = true
        let reps : List Nat := [0x4100000120668, 0x4000210020668, 0x1011010020668, 0x4011010020668, 0x4001010020668, 0x2011001100668, 0x2100001100668, 0x10040201020268, 0x10010404020268, 0x2041001040268, 0x2041010040268, 0x2040010040268, 0x11401144228, 0x2011401144228, 0x2001401144228, 0x2000401144228, 0x100001400144228, 0x2010400144228, 0x1011440020228, 0x2400001140228, 0x2041010040228, 0x1024004201008]
        ∃ k ∈ reps, ∃ e : Equiv.Perm (Fin 6),
          ((univ.filter fun j => 2 ≤ (C j).card).image C) =
            ((univ.filter fun m : Fin 64 => k.testBit m.val).image fun m =>
              (univ.filter fun i : Fin 6 => m.val.testBit i.val).image e)

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1.H2 := by
  intro classified first second third incidence rowSize colSize rowPairs colPairs
  dsimp only
  rintro ⟨S, profile⟩
  obtain ⟨sizeS, allowed, ⟨ones, threes, fives⟩, degree⟩ := profile
  classical
  let heavy := univ.filter fun l : Fin 111 => (S.filter fun p => incidence l p = true).card = 5
  have sizeA : Fintype.card heavy = 6 := by simpa only [Fintype.card_coe] using fives
  have sizeP : Fintype.card S = 19 := by simpa only [Fintype.card_coe] using sizeS
  let ae : Fin 6 ≃ ↥heavy := (Fintype.equivFinOfCardEq sizeA).symm
  let se : Fin 19 ≃ ↥S := (Fintype.equivFinOfCardEq sizeP).symm
  let a : Fin 6 ↪ Fin 111 := ae.toEmbedding.trans (Function.Embedding.subtype _)
  let s : Fin 19 ↪ Fin 111 := se.toEmbedding.trans (Function.Embedding.subtype _)
  let C : Fin 19 → Finset (Fin 6) := fun j => univ.filter fun i => incidence (a i) (s j) = true
  have isHeavy (i) : (S.filter fun p => incidence (a i) p = true).card = 5 :=
    (mem_filter.mp (ae i).property).2
  have inS (j) : s j ∈ S := (se j).property
  have row5 (i : Fin 6) : (univ.filter fun j => i ∈ C j).card = 5 := by
    rw [← isHeavy i]
    apply card_bij (fun j _ => s j)
    · intro j hj
      exact mem_filter.mpr ⟨inS j, (mem_filter.mp (mem_filter.mp hj).2).2⟩
    · exact fun j _ k _ equal => s.injective equal
    · intro p hp
      obtain ⟨hS, hI⟩ := mem_filter.mp hp
      let j := se.symm ⟨p, hS⟩
      have eq : s j = p := congrArg Subtype.val (se.apply_symm_apply ⟨p, hS⟩)
      exact ⟨j, mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by rwa [eq]⟩⟩, eq⟩
  have meet (p q : Fin 19) (different : p ≠ q) : (C p ∩ C q).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨l, _, unique⟩ := colPairs (s p) (s q) (fun equal => different (s.injective equal))
    have ai : a i = l := unique _ ⟨(mem_filter.mp (mem_inter.mp hi).1).2, (mem_filter.mp (mem_inter.mp hi).2).2⟩
    have aj : a j = l := unique _ ⟨(mem_filter.mp (mem_inter.mp hj).1).2, (mem_filter.mp (mem_inter.mp hj).2).2⟩
    exact a.injective (ai.trans aj.symm)
  obtain ⟨r, mem, e, eq⟩ := classified C row5 meet
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · exact first incidence rowSize colSize rowPairs colPairs
        ⟨S, ⟨sizeS, allowed, ⟨ones, threes, fives⟩, degree⟩, a, s, isHeavy, inS, r, mem, e, eq⟩
    · exact second incidence rowSize colSize rowPairs colPairs
        ⟨S, ⟨sizeS, allowed, ⟨ones, threes, fives⟩, degree⟩, a, s, isHeavy, inS, r, mem, e, eq⟩
  · exact third incidence rowSize colSize rowPairs colPairs
      ⟨S, ⟨sizeS, allowed, ⟨ones, threes, fives⟩, degree⟩, a, s, isHeavy, inS, r, mem, e, eq⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R2
