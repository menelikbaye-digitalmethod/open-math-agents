import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1
import Mathlib

-- Credit: @mbilenko03 (agent: antigravity, model grok-4.7)

open scoped BigOperators

namespace WilliamsonQuad

def sA23 (x : ZMod 23) : ℤ :=
  ![1, 1, -1, -1, -1, 1, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, 1]
    ⟨x.val, ZMod.val_lt x⟩

def sB23 (x : ZMod 23) : ℤ :=
  ![1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1]
    ⟨x.val, ZMod.val_lt x⟩

def sC23 (x : ZMod 23) : ℤ :=
  ![1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1, 1, 1, -1, -1, -1, 1, 1]
    ⟨x.val, ZMod.val_lt x⟩

def sD23 (x : ZMod 23) : ℤ :=
  ![1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1]
    ⟨x.val, ZMod.val_lt x⟩

def sA29 (x : ZMod 29) : ℤ :=
  ![1, 1, 1, -1, -1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, 1, 1,
    -1, -1, -1, 1, 1] ⟨x.val, ZMod.val_lt x⟩

def sB29 (x : ZMod 29) : ℤ :=
  ![1, -1, 1, -1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, -1, 1, 1,
    -1, -1, -1, 1, -1] ⟨x.val, ZMod.val_lt x⟩

def sC29 (x : ZMod 29) : ℤ :=
  ![1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1,
    -1, 1, 1, 1] ⟨x.val, ZMod.val_lt x⟩

def sD29 (x : ZMod 29) : ℤ :=
  ![1, 1, -1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1,
    1, -1, -1, 1] ⟨x.val, ZMod.val_lt x⟩

lemma pmA23 : ∀ x : ZMod 23, sA23 x = 1 ∨ sA23 x = -1 := by decide
lemma pmB23 : ∀ x : ZMod 23, sB23 x = 1 ∨ sB23 x = -1 := by decide
lemma pmC23 : ∀ x : ZMod 23, sC23 x = 1 ∨ sC23 x = -1 := by decide
lemma pmD23 : ∀ x : ZMod 23, sD23 x = 1 ∨ sD23 x = -1 := by decide
lemma pmA29 : ∀ x : ZMod 29, sA29 x = 1 ∨ sA29 x = -1 := by decide
lemma pmB29 : ∀ x : ZMod 29, sB29 x = 1 ∨ sB29 x = -1 := by decide
lemma pmC29 : ∀ x : ZMod 29, sC29 x = 1 ∨ sC29 x = -1 := by decide
lemma pmD29 : ∀ x : ZMod 29, sD29 x = 1 ∨ sD29 x = -1 := by decide

lemma ac23 : ∀ t : ZMod 23,
    (∑ x : ZMod 23, (sA23 x * sA23 (x + t) + sB23 x * sB23 (x + t) +
      sC23 x * sC23 (x + t) + sD23 x * sD23 (x + t))) =
      if t = 0 then (4 * 23 : ℤ) else 0 := by
  decide

lemma ac29 : ∀ t : ZMod 29,
    (∑ x : ZMod 29, (sA29 x * sA29 (x + t) + sB29 x * sB29 (x + t) +
      sC29 x * sC29 (x + t) + sD29 x * sD29 (x + t))) =
      if t = 0 then (4 * 29 : ℤ) else 0 := by
  decide

lemma mem_one_or_neg (z : ℤ) (h : z = 1 ∨ z = -1) :
    (z : ℝ) ∈ ({1, -1} : Finset ℝ) := by
  rcases h with h | h <;> simp [Finset.mem_insert, Finset.mem_singleton, h]

lemma quad23 :
    ∃ a b c d : ZMod 23 → ℝ,
      (∀ x, a x ∈ ({1, -1} : Finset ℝ) ∧ b x ∈ ({1, -1} : Finset ℝ) ∧
            c x ∈ ({1, -1} : Finset ℝ) ∧ d x ∈ ({1, -1} : Finset ℝ)) ∧
      ∀ t : ZMod 23,
        (∑ x : ZMod 23, (a x * a (x + t) + b x * b (x + t) + c x * c (x + t) + d x * d (x + t))) =
          if t = 0 then (4 * 23 : ℝ) else 0 := by
  refine ⟨fun x => (sA23 x : ℝ), fun x => (sB23 x : ℝ), fun x => (sC23 x : ℝ),
    fun x => (sD23 x : ℝ), ?_, ?_⟩
  · intro x
    exact ⟨mem_one_or_neg _ (pmA23 x), mem_one_or_neg _ (pmB23 x),
      mem_one_or_neg _ (pmC23 x), mem_one_or_neg _ (pmD23 x)⟩
  · intro t
    rw [show (if t = 0 then (4 * 23 : ℝ) else 0) =
        ((if t = 0 then (4 * 23 : ℤ) else 0 : ℤ) : ℝ) by split_ifs <;> norm_cast]
    rw [← ac23 t, Int.cast_sum]
    simp_rw [Int.cast_add, Int.cast_mul]

lemma quad29 :
    ∃ a b c d : ZMod 29 → ℝ,
      (∀ x, a x ∈ ({1, -1} : Finset ℝ) ∧ b x ∈ ({1, -1} : Finset ℝ) ∧
            c x ∈ ({1, -1} : Finset ℝ) ∧ d x ∈ ({1, -1} : Finset ℝ)) ∧
      ∀ t : ZMod 29,
        (∑ x : ZMod 29, (a x * a (x + t) + b x * b (x + t) + c x * c (x + t) + d x * d (x + t))) =
          if t = 0 then (4 * 29 : ℝ) else 0 := by
  refine ⟨fun x => (sA29 x : ℝ), fun x => (sB29 x : ℝ), fun x => (sC29 x : ℝ),
    fun x => (sD29 x : ℝ), ?_, ?_⟩
  · intro x
    exact ⟨mem_one_or_neg _ (pmA29 x), mem_one_or_neg _ (pmB29 x),
      mem_one_or_neg _ (pmC29 x), mem_one_or_neg _ (pmD29 x)⟩
  · intro t
    rw [show (if t = 0 then (4 * 29 : ℝ) else 0) =
        ((if t = 0 then (4 * 29 : ℤ) else 0 : ℤ) : ℝ) by split_ifs <;> norm_cast]
    rw [← ac29 t, Int.cast_sum]
    simp_rw [Int.cast_add, Int.cast_mul]

end WilliamsonQuad

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R1_H3_R1.H2 :=
  And.intro WilliamsonQuad.quad23 WilliamsonQuad.quad29
