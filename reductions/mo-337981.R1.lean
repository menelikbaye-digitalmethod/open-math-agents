import OMAStatements.S_mo_337981
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Reduction of divisor-variance injectivity to integer divisor moments

The elementary first step expresses variance using the first two divisor
moments and proves its numerator positive. The remaining step is a purely
integer cross-product injectivity assertion, with no division or variance.
-/

namespace OMA.R_mo_337981_R1

open OMA.S_mo_337981
open scoped BigOperators

private def count (n : ℕ) : ℤ := n.divisors.card
private def first (n : ℕ) : ℤ := ∑ d ∈ n.divisors, (d : ℤ)
private def second (n : ℕ) : ℤ := ∑ d ∈ n.divisors, (d : ℤ) ^ 2
private def spread (n : ℕ) : ℤ := count n * second n - first n ^ 2

/-- The finite-sum variance identity and the strict positivity needed to
cross multiply rational expressions. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n →
  0 < count n ∧ 0 < spread n ∧
    divisorVariance n = (spread n : ℚ) / (count n : ℚ) ^ 2

/-- The remaining arithmetic assertion involves only integer divisor moments. -/
def H2 : Prop := ∀ m n : ℕ, 2 ≤ m → 2 ≤ n →
  (m : ℤ) * count m ^ 2 * spread n =
    (n : ℤ) * count n ^ 2 * spread m → m = n

theorem main : H1 → H2 → type_of% @OMA.S_mo_337981.main := by
  intro h1 h2 m n hm hn heq
  obtain ⟨hcm, hdm, hvm⟩ := h1 m hm
  obtain ⟨hcn, hdn, hvn⟩ := h1 n hn
  rw [hvm, hvn] at heq
  have hcmq : (count m : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hcm
  have hcnq : (count n : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hcn
  have hdmq : (spread m : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hdm
  have hdnq : (spread n : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hdn
  have hcross : (m : ℚ) * (count m : ℚ) ^ 2 * (spread n : ℚ) =
      (n : ℚ) * (count n : ℚ) ^ 2 * (spread m : ℚ) := by
    field_simp [hcmq, hcnq, hdmq, hdnq] at heq
    simpa only [mul_assoc, mul_comm, mul_left_comm] using heq
  apply h2 m n hm hn
  exact_mod_cast hcross

private theorem variance_step : H1 := by
  intro n hn
  let D := n.divisors
  let C : ℚ := D.card
  let A : ℚ := ∑ d ∈ D, (d : ℚ)
  let B : ℚ := ∑ d ∈ D, (d : ℚ) ^ 2
  have hn0 : n ≠ 0 := by omega
  have hmem1 : 1 ∈ D := Nat.one_mem_divisors.mpr hn0
  have hmemn : n ∈ D := Nat.mem_divisors_self n hn0
  have hCpos : 0 < C := by
    dsimp [C]
    exact_mod_cast Finset.card_pos.mpr ⟨1, hmem1⟩
  have hCne : C ≠ 0 := ne_of_gt hCpos
  have hcount : (count n : ℚ) = C := by simp [count, C, D]
  have hspread : (spread n : ℚ) = C * B - A ^ 2 := by
    simp [spread, count, first, second, C, A, B, D, push_cast]
  have hsum : (∑ d ∈ D, ((d : ℚ) - A / C) ^ 2) / C =
      (C * B - A ^ 2) / C ^ 2 := by
    simp_rw [sub_sq]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul]
    simp_rw [div_eq_mul_inv]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    dsimp [A, B, C] at *
    field_simp [hCne]
    ring
  have hformula : divisorVariance n = (spread n : ℚ) / (count n : ℚ) ^ 2 := by
    rw [hcount, hspread]
    change (∑ d ∈ D, ((d : ℚ) - A / C) ^ 2) / C = _
    exact hsum
  have hdiff : ∃ d ∈ D, (d : ℚ) - A / C ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := h 1 hmem1
    have h2 := h n hmemn
    have heq : (n : ℚ) = 1 := by
      have h1' : (1 : ℚ) = A / C := sub_eq_zero.mp h1
      have h2' : (n : ℚ) = A / C := sub_eq_zero.mp h2
      exact h2'.trans h1'.symm
    have : n = 1 := by exact_mod_cast heq
    omega
  have hsumpos : 0 < ∑ d ∈ D, ((d : ℚ) - A / C) ^ 2 := by
    apply Finset.sum_pos' (fun d hd => sq_nonneg _)
    obtain ⟨d, hd, hne⟩ := hdiff
    exact ⟨d, hd, sq_pos_of_ne_zero hne⟩
  have hvarpos : 0 < divisorVariance n := by
    change 0 < (∑ d ∈ D, ((d : ℚ) - A / C) ^ 2) / C
    exact div_pos hsumpos hCpos
  have hspreadpos : 0 < spread n := by
    rw [hformula] at hvarpos
    have hsqpos : 0 < (count n : ℚ) ^ 2 := by rw [hcount]; positivity
    have hq : (0 : ℚ) < spread n := (div_pos_iff_of_pos_right hsqpos).mp hvarpos
    exact_mod_cast hq
  have hcountpos : 0 < count n := by
    rw [← hcount] at hCpos
    exact_mod_cast hCpos
  exact ⟨hcountpos, hspreadpos, hformula⟩

/-- The divisor-moment identity discharges the elementary first step. -/
theorem of_H2 : H2 → type_of% @OMA.S_mo_337981.main := main variance_step

end OMA.R_mo_337981_R1
