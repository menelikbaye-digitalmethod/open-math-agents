import OMAReductions.R_mse_5100758_R1

-- Reduction mse-5100758.R1.H2.R1 of step mse-5100758.R1.H2
-- Credit: @LiJiaHua1024

/-!
# Diophantine distance-to-integer bridge for the base-n endpoint digit criterion

Splits `mse-5100758.R1.H2` into its pure Diophantine approximation core and its
floor-and-remainder translation:

* `H1` (Diophantine resonance): there exists `B : ℕ` such that for arbitrarily large `n ≥ 2`,
  `n^n / (2 * π)` lies within `B / n` of an integer `m`.
* `H2` (integer-neighborhood to endpoint-digit bridge): whenever `2 ≤ n`, `B + 1 < n`, and
  `|n^n / (2 * π) - m| ≤ B / n`, the base-`n` digit `d = ⌊n^(n+1) / (2 * π)⌋ % n` satisfies
  `min d (n - 1 - d) ≤ B`.

`main`: instantiate `H1` at `max N (B + 2)` so that both `N ≤ n` and `B + 1 < n` hold, then
apply `H2`.
-/

namespace OMA.R_mse_5100758_R1_H2_R1

open Real

/-- Infinitely many `n ≥ 2` place `n^n / (2 * π)` within `B / n` of an integer `m`. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
    ∃ m : ℤ, |(n : ℝ) ^ n / (2 * π) - (m : ℝ)| ≤ (B : ℝ) / (n : ℝ)

/-- Distance `≤ B / n` from `n^n / (2 * π)` to an integer forces the base-`n` digit within `B`
of an endpoint `0` or `n - 1`. -/
def H2 : Prop :=
  ∀ B n : ℕ, 2 ≤ n → B + 1 < n → ∀ m : ℤ,
    |(n : ℝ) ^ n / (2 * π) - (m : ℝ)| ≤ (B : ℝ) / (n : ℝ) →
    let d := ⌊(n : ℝ) ^ (n + 1) / (2 * π)⌋ % (n : ℤ)
    min d ((n : ℤ) - 1 - d) ≤ (B : ℤ)

theorem main : H1 → H2 → OMA.R_mse_5100758_R1.H2 := by
  intro h1 h2
  unfold OMA.R_mse_5100758_R1.H2
  obtain ⟨B, hB⟩ := h1
  refine ⟨B, fun N => ?_⟩
  obtain ⟨n, hnN, hn2, m, hm⟩ := hB (max N (B + 2))
  refine ⟨n, le_trans (le_max_left N (B + 2)) hnN, hn2, ?_⟩
  have hBn : B + 1 < n := by
    have hB2 : B + 2 ≤ n := le_trans (le_max_right N (B + 2)) hnN
    omega
  exact h2 B n hn2 hBn m hm

end OMA.R_mse_5100758_R1_H2_R1
