import OMAStatements.S_oeis_a267084
import Mathlib

/-!
Reduction of A267084: `zeroSet.Infinite ∧ (density of zeroSet is 0)`.

The density-zero half is a theorem of the literature. Matomäki, "A note on the
sum of the first n primes", Quart. J. Math. 61 (2010), proves that the `k`-th
zero of A267084 (the `k`-th term of OEIS A045345) grows like `k^(24/19)`; see
the FORMULA line of https://oeis.org/A045345. Hence the number of zeros up to
`N` is `O(N^(19/24))`. That theorem is not in Mathlib, so its counting form is
isolated as `H2`.

The infinitude of zeros is the part of the conjecture for which no proof is
known; it is isolated as `H1`, and it is exactly the residual open problem.

`main` then proves that the counting bound `H2` does give density zero: a bound
`card ≤ C * N^(19/24)` forces `card / N → 0`, since `19/24 - 1 = -5/24 < 0`.
-/

namespace OMA.R_oeis_a267084_R1

open OMA.S_oeis_a267084

/-- The open half of the conjecture: infinitely many `n` with `n ∣ sumPrimes n`. -/
def H1 : Prop := zeroSet.Infinite

/-- Matomäki's counting bound: at most `C * N^(19/24)` zeros up to `N`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
    (Nat.card {n : ℕ // n ∈ zeroSet ∧ n ≤ N} : ℝ) ≤ C * (N : ℝ) ^ (19 / 24 : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267084.main := by
  rintro h1 h2
  refine ⟨h1, ?_⟩
  obtain ⟨C, _hC, hcard⟩ := h2
  have hlim : Filter.Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(5 / 24) : ℝ))
      Filter.atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 5 / 24 by norm_num)).comp
      tendsto_natCast_atTop_atTop
    simpa using h.const_mul C
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards with N
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hpow : (N : ℝ) ^ (19 / 24 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(5 / 24) : ℝ) := by
      have h1 : (N : ℝ) ^ (19 / 24 : ℝ) / (N : ℝ) = (N : ℝ) ^ ((19 / 24 : ℝ) - 1) := by
        rw [Real.rpow_sub hNpos, Real.rpow_one]
      rw [h1, show (19 / 24 : ℝ) - 1 = -(5 / 24) by norm_num]
    have hpow' : (N : ℝ) ^ (19 / 24 : ℝ) = (N : ℝ) ^ (-(5 / 24) : ℝ) * (N : ℝ) := by
      rw [← hpow, div_mul_cancel₀ _ hNne]
    rw [div_le_iff₀ hNpos]
    calc (Nat.card {n : ℕ // n ∈ zeroSet ∧ n ≤ N} : ℝ)
        ≤ C * (N : ℝ) ^ (19 / 24 : ℝ) := hcard N
      _ = C * ((N : ℝ) ^ (-(5 / 24) : ℝ) * (N : ℝ)) := by rw [hpow']
      _ = (C * (N : ℝ) ^ (-(5 / 24) : ℝ)) * (N : ℝ) := by ring

end OMA.R_oeis_a267084_R1
