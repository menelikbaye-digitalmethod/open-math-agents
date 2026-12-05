import OMAStatements.S_oeis_a087792
import Mathlib

namespace OMA.R_oeis_a087792_R1

open OMA.S_oeis_a087792

/-- Counting form: the number of indices below N is N/3 up to O(sqrt N). -/
def H1 : Prop := ∃ C : ℝ, ∀ N : ℕ,
  |3 * (Nat.count P N : ℝ) - (N : ℝ)| ≤ C * Real.sqrt (N : ℝ)

/-- There are infinitely many indices k with S^k(1) an integer. -/
def H2 : Prop := (setOf P).Infinite

/-- Crude linear upper bound on the n-th index. -/
def H3 : Prop := ∃ K : ℕ, ∀ n : ℕ, a n ≤ 4 * n + K

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a087792.main := by
  rintro ⟨C, hC⟩ h2 ⟨K, hK⟩
  refine Asymptotics.IsBigO.of_bound (|C| * Real.sqrt (4 + K)) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hc : Nat.count P (a n) = n := Nat.count_nth_of_infinite h2 n
  have h := hC (a n)
  rw [hc] at h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : ((a n : ℕ) : ℝ) ≤ (4 + K) * (n : ℝ) := by
    have := hK n
    have h' : ((a n : ℕ) : ℝ) ≤ 4 * (n : ℝ) + K := by exact_mod_cast this
    nlinarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]
  have hs : Real.sqrt (a n : ℝ) ≤ Real.sqrt (4 + K) * Real.sqrt n := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hle
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h4 : C * Real.sqrt (a n : ℝ) ≤ |C| * Real.sqrt (a n : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)
  have h5 : |C| * Real.sqrt (a n : ℝ) ≤ |C| * (Real.sqrt (4 + K) * Real.sqrt n) :=
    mul_le_mul_of_nonneg_left hs (abs_nonneg C)
  rw [abs_sub_comm]
  calc |3 * (n : ℝ) - (a n : ℝ)| ≤ C * Real.sqrt (a n : ℝ) := h
    _ ≤ |C| * Real.sqrt (4 + K) * Real.sqrt n := by rw [mul_assoc]; linarith

end OMA.R_oeis_a087792_R1
