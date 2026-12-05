import OMAStatements.S_erdos_334

-- Reduction erdos-334.R1 of Erdős Problem 334
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős Problem 334: `k = 1` proved here, `k = 2`, `k ≥ 3`

The case `k = 1` is proved in this file. For `n ≥ 2` write `n = (n - 1) + 1`. Every prime
factor of `n - 1` is at most `n - 1`, and `1` has no prime factor, so both summands are
`(n - 1)`-smooth. Hence the best smoothness bound of `n` is at most `n - 1 ≤ n`.

What is left is split by the exponent.

* `H1`: `k = 2`, every large `n` is a sum of two numbers all of whose prime factors are at most
  `√n`.
* `H2`: all exponents `k ≥ 3`.
-/

namespace OMA.R_erdos_334_R1

open OMA.S_erdos_334

/-- The exponent `k = 2`. -/
def H1 : Prop :=
  ∀ᶠ n in Filter.atTop, (bestSmoothBound n) ^ 2 ≤ n

/-- All exponents `k ≥ 3`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ n in Filter.atTop, (bestSmoothBound n) ^ k ≤ n

/-- For `n ≥ 2` the decomposition `n = (n - 1) + 1` gives the bound `n - 1`. -/
lemma bestSmoothBound_le (n : ℕ) (hn : 2 ≤ n) : bestSmoothBound n ≤ n - 1 := by
  apply Nat.sInf_le
  refine ⟨n - 1, 1, by omega, ?_, ?_⟩
  · intro p _ hdvd
    exact Nat.le_of_dvd (by omega) hdvd
  · intro p hp hdvd
    rw [Nat.dvd_one] at hdvd
    rw [hdvd] at hp
    exact absurd hp Nat.not_prime_one

theorem main : H1 → H2 → type_of% @OMA.S_erdos_334.main := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge k 3 with h3 | h3
  · have h12 : k = 1 ∨ k = 2 := by omega
    rcases h12 with rfl | rfl
    · refine Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩
      rw [pow_one]
      have := bestSmoothBound_le n hn
      omega
    · exact h1
  · exact h2 k h3

end OMA.R_erdos_334_R1
