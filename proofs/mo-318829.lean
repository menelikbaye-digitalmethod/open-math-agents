import OMAStatements.S_mo_318829
import Mathlib

open OMA.S_mo_318829 MeasureTheory ProbabilityTheory
open scoped NNReal

theorem pm_eq (μ : ℝ≥0) (n : ℕ) :
    poissonMass μ n = Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ n / (n.factorial : ℝ) := by
  unfold poissonMass; rw [poissonMeasure_real_singleton]

theorem pm_nonneg (μ : ℝ≥0) (n : ℕ) : 0 ≤ poissonMass μ n := by
  rw [pm_eq]; positivity

theorem pm_hasSum (μ : ℝ≥0) : HasSum (poissonMass μ) 1 := by
  have := hasSum_one_poissonMeasure μ
  convert this using 1
  funext n
  exact pm_eq μ n

theorem pm_le_one (μ : ℝ≥0) (n : ℕ) : poissonMass μ n ≤ 1 :=
  le_hasSum (pm_hasSum μ) n (fun j _ => pm_nonneg μ j)

theorem pm_succ (μ : ℝ≥0) (n : ℕ) :
    ((n : ℝ) + 1) * poissonMass μ (n + 1) = (μ : ℝ) * poissonMass μ n := by
  rw [pm_eq, pm_eq, Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem pm_shift_le (μ : ℝ≥0) (y k : ℕ) :
    poissonMass μ (y + k) ≤ poissonMass μ y * ((μ : ℝ) ^ k / (k.factorial : ℝ)) := by
  rw [pm_eq, pm_eq]
  have h : ((y.factorial : ℝ) * k.factorial) ≤ (y + k).factorial := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add y k)
  have e : Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ y / (y.factorial : ℝ) * ((μ : ℝ) ^ k / (k.factorial : ℝ))
      = Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ (y + k) / ((y.factorial : ℝ) * k.factorial) := by
    rw [pow_add]; field_simp
  rw [e]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity) h

theorem term_summable (μ₁ μ₂ : ℝ≥0) (k : ℕ) :
    Summable (fun y => poissonMass μ₁ (y + k) * poissonMass μ₂ y) :=
  Summable.of_nonneg_of_le (fun y => mul_nonneg (pm_nonneg _ _) (pm_nonneg _ _))
    (fun y => mul_le_of_le_one_right (pm_nonneg _ _) (pm_le_one _ _))
    ((summable_nat_add_iff k).2 (pm_hasSum μ₁).summable)

theorem S_nonneg (μ₁ μ₂ : ℝ≥0) (k : ℕ) : 0 ≤ skellamMass μ₁ μ₂ k :=
  tsum_nonneg fun y => mul_nonneg (pm_nonneg _ _) (pm_nonneg _ _)

theorem S_le (μ₁ μ₂ : ℝ≥0) (k : ℕ) :
    skellamMass μ₁ μ₂ k ≤ (μ₁ : ℝ) ^ k / (k.factorial : ℝ) := by
  have hs := ((pm_hasSum μ₁).mul_right ((μ₁ : ℝ) ^ k / (k.factorial : ℝ)))
  rw [one_mul] at hs
  rw [← hs.tsum_eq]
  unfold skellamMass
  apply Summable.tsum_le_tsum _ (term_summable μ₁ μ₂ k) hs.summable
  intro y
  exact (mul_le_of_le_one_right (pm_nonneg _ _) (pm_le_one _ _)).trans (pm_shift_le μ₁ y k)

theorem S_summable (μ₁ μ₂ : ℝ≥0) : Summable (skellamMass μ₁ μ₂) :=
  Summable.of_nonneg_of_le (S_nonneg μ₁ μ₂) (S_le μ₁ μ₂) (Real.summable_pow_div_factorial _)

theorem S_rec (μ₁ μ₂ : ℝ≥0) (j : ℕ) :
    ((j : ℝ) + 1) * skellamMass μ₁ μ₂ (j + 1) =
      (μ₁ : ℝ) * skellamMass μ₁ μ₂ j - (μ₂ : ℝ) * skellamMass μ₁ μ₂ (j + 2) := by
  set a := poissonMass μ₁
  set b := poissonMass μ₂
  let g : ℕ → ℝ := fun y => (y : ℝ) * (a (y + (j + 1)) * b y)
  have hg1 : HasSum (fun y => g (y + 1)) ((μ₂ : ℝ) * skellamMass μ₁ μ₂ (j + 2)) := by
    have h0 := (term_summable μ₁ μ₂ (j + 2)).hasSum.mul_left (μ₂ : ℝ)
    have ef : (fun y => g (y + 1)) = fun y => (μ₂ : ℝ) * (a (y + (j + 2)) * b y) := by
      funext y
      simp only [g]
      have e : y + 1 + (j + 1) = y + (j + 2) := by omega
      rw [e]
      have := pm_succ μ₂ y
      push_cast
      linear_combination a (y + (j + 2)) * this
    rw [ef]
    exact h0
  have hg : HasSum g ((μ₂ : ℝ) * skellamMass μ₁ μ₂ (j + 2)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [g] using hg1
  have h1 := (term_summable μ₁ μ₂ j).hasSum.mul_left (μ₁ : ℝ)
  have h3 := h1.sub hg
  have h4 := (term_summable μ₁ μ₂ (j + 1)).hasSum.mul_left ((j : ℝ) + 1)
  have ef : (fun y => (μ₁ : ℝ) * (a (y + j) * b y) - g y) =
      fun y => ((j : ℝ) + 1) * (a (y + (j + 1)) * b y) := by
    funext y
    simp only [g]
    have := pm_succ μ₁ (y + j)
    have e : y + j + 1 = y + (j + 1) := by omega
    rw [e] at this
    push_cast at this
    linear_combination (-(b y)) * this
  rw [ef] at h3
  exact h4.unique h3

theorem OMA.solution : type_of% @OMA.S_mo_318829.main := by
  intro μ₁ μ₂ _ _ r
  set S := skellamMass μ₁ μ₂ with hSdef
  have hN := (S_summable μ₁ μ₂).hasSum
  have hA := (hN.mul_left (μ₁ : ℝ)).sub (((hasSum_nat_add_iff' 2).2 hN).mul_left (μ₂ : ℝ))
  have hT : HasSum (fun k : ℕ => (k : ℝ) * S k)
      (((μ₁ : ℝ) - μ₂) * nonnegativeMass μ₁ μ₂ + (μ₂ : ℝ) * S 0 + (μ₂ : ℝ) * S 1) := by
    rw [← hasSum_nat_add_iff' 1]
    convert hA using 1
    · funext j
      push_cast
      exact S_rec μ₁ μ₂ j
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, nonnegativeMass]
      push_cast
      rw [← hSdef]
      ring
  rw [hT.tsum_eq]
  have hr2 : r ^ 2 = (μ₁ : ℝ) * μ₂ := by
    simp only [r]
    rw [Real.sq_sqrt (by positivity)]
  have hexp : Real.exp (-((μ₁ : ℝ) + μ₂)) = Real.exp (-(μ₁ : ℝ)) * Real.exp (-(μ₂ : ℝ)) := by
    rw [neg_add, Real.exp_add]
  have hS0 : S 0 = Real.exp (-((μ₁ : ℝ) + μ₂)) * besselI 0 (2 * r) := by
    simp only [hSdef, skellamMass, besselI]
    rw [← tsum_mul_left]
    congr 1
    funext y
    rw [pm_eq, pm_eq, hexp]
    have e2 : (2 * r / 2) ^ (2 * y + 0) = ((μ₁ : ℝ) * μ₂) ^ y := by
      rw [← hr2, ← pow_mul]; ring
    rw [e2, mul_pow]
    field_simp
    simp
  have hS1 : (μ₂ : ℝ) * S 1 = Real.exp (-((μ₁ : ℝ) + μ₂)) * (r * besselI 1 (2 * r)) := by
    simp only [hSdef, skellamMass, besselI]
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    congr 1
    funext y
    rw [pm_eq, pm_eq, hexp]
    have e2 : r * (2 * r / 2) ^ (2 * y + 1) = ((μ₁ : ℝ) * μ₂) ^ (y + 1) := by
      rw [← hr2, ← pow_mul]; ring
    have e3 : Real.exp (-(μ₁ : ℝ)) * Real.exp (-(μ₂ : ℝ)) * (r * ((2 * r / 2) ^ (2 * y + 1) /
        ((y.factorial : ℝ) * ((y + 1).factorial : ℝ)))) = Real.exp (-(μ₁ : ℝ)) * Real.exp (-(μ₂ : ℝ)) *
        ((r * (2 * r / 2) ^ (2 * y + 1)) / ((y.factorial : ℝ) * ((y + 1).factorial : ℝ))) := by ring
    rw [e3, e2, mul_pow]
    field_simp
    ring
  rw [hS1, hS0]
  ring
