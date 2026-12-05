import OMAStatements.S_mo_408125
import Mathlib

/-!
# Reduction of MathOverflow 408125 (small inverse powers of 2 modulo powers of 3)

Write `x` for the residue of `2^(-t)` modulo `3^n`. Then `2^t x` is congruent to 1 and is
even, so it is at least `3^n + 1`: the residue always exceeds `3^n / 2^t`. For the exponents
with `2^t ≤ n²` this already gives the bound `3^n / n²` of the question, so only the
exponents with `2^t > n²` remain.

* `H1`, the short range: `3^n < 2^t x` for all `n, t ≥ 1`.
* `H2`, the open tail: the bound `c 3^n / n²` for the exponents `t ≤ n` with `n² < 2^t`.
-/

-- Credit: @01-1

namespace OMA.R_mo_408125_R1
open OMA.S_mo_408125

/-- Short range: the residue of `2^(-t)` modulo `3^n` exceeds `3^n / 2^t`. -/
def H1 : Prop :=
  ∀ n t : ℕ, 1 ≤ n → 1 ≤ t → 3 ^ n < 2 ^ t * invPow2 n t

/-- Open tail: the bound of the question for the exponents with `n² < 2^t`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ∀ t ∈ Finset.Icc 1 n, n ^ 2 < 2 ^ t → c * (3 : ℝ) ^ n / (n : ℝ) ^ 2 < (invPow2 n t : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_408125.main := by
  intro H1 H2
  obtain ⟨c, hc, h2⟩ := H2
  refine ⟨min c 1, lt_min hc one_pos, ?_⟩
  filter_upwards [h2, Filter.eventually_ge_atTop 1] with n hn hn1 t ht
  have hnpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  by_cases hlt : n ^ 2 < 2 ^ t
  · refine lt_of_le_of_lt ?_ (hn t ht hlt)
    gcongr
    exact min_le_left _ _
  · have ht1 : 1 ≤ t := (Finset.mem_Icc.1 ht).1
    have hle : 2 ^ t ≤ n ^ 2 := not_lt.1 hlt
    have hnat : 3 ^ n < n ^ 2 * invPow2 n t :=
      lt_of_lt_of_le (H1 n t hn1 ht1) (Nat.mul_le_mul_right _ hle)
    have hreal : (3 : ℝ) ^ n < (n : ℝ) ^ 2 * (invPow2 n t : ℝ) := by exact_mod_cast hnat
    have h1 : min c 1 * (3 : ℝ) ^ n / (n : ℝ) ^ 2 ≤ (3 : ℝ) ^ n / (n : ℝ) ^ 2 := by
      gcongr
      have := min_le_right c 1
      nlinarith
    refine lt_of_le_of_lt h1 ?_
    rw [div_lt_iff₀ hnpos]
    linarith

end OMA.R_mo_408125_R1
