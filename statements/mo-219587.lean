import Mathlib

/-!
# Divisors of `N` in short intervals `[a, a + N^(1/α)]`

Source: https://mathoverflow.net/questions/219587

For `α ≥ 2` and `1 < a < N - N^(1/α)`, let `σ_{0,a}(N, α)` be the number of divisors of `N`
lying in the interval `[a, a + N^(1/α)]`, let `β(N, α) = max_a σ_{0,a}(N, α)`, and let
`γ(N₀, α) = max_{N < N₀} β(N, α)`. The question asks how fast these quantities grow.

The answer on MathOverflow (Luca Ghidelli) settles the order of growth: for fixed `α ≥ 2`,
`γ(N, α) = N^(Θ(1 / log log N))` as `N → ∞`. The upper bound follows from the divisor bound
(Wigert), and the lower bound from numbers `n_T * m` with `n_T` the product of the primes
below `T` and `m` of size about `n_T^(α - 1)`.

Formalized here: for every real `α ≥ 2` there are constants `0 < c` and `0 < C` and a
threshold `N₁` such that for all `N ≥ N₁`,
`N^(c / log log N) ≤ γ(N, α) ≤ N^(C / log log N)`.

Conventions: `α` and `a` are real numbers, `N^(1/α)` is the real power, the interval is the
closed interval `a ≤ d ≤ a + N^(1/α)`, and the maximum over `a` ranges over all real `a`
with `1 < a < N - N^(1/α)` (it is a maximum of a bounded set of natural numbers, written as a
supremum; it is `0` if no such `a` exists). `γ N α` is the maximum of `β n α` over `n < N`.
-/

namespace OMA.S_mo_219587

open Real

/-- `σ_{0,a}(N, α)`: the number of divisors `d` of `N` with `a ≤ d ≤ a + N^(1/α)`. -/
noncomputable def sigmaA (a : ℝ) (N : ℕ) (α : ℝ) : ℕ :=
  ((Nat.divisors N).filter (fun d : ℕ => a ≤ (d : ℝ) ∧ (d : ℝ) ≤ a + (N : ℝ) ^ (1 / α))).card

/-- `β(N, α)`: the maximum of `σ_{0,a}(N, α)` over real `a` with `1 < a < N - N^(1/α)`. -/
noncomputable def beta (N : ℕ) (α : ℝ) : ℕ :=
  sSup {k : ℕ | ∃ a : ℝ, 1 < a ∧ a < (N : ℝ) - (N : ℝ) ^ (1 / α) ∧ k = sigmaA a N α}

/-- `γ(N, α) = max_{n < N} β(n, α)`. -/
noncomputable def gamma (N : ℕ) (α : ℝ) : ℕ :=
  (Finset.range N).sup (fun n => beta n α)

theorem main : ∀ α : ℝ, 2 ≤ α →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      (N : ℝ) ^ (c / Real.log (Real.log N)) ≤ (gamma N α : ℝ) ∧
        (gamma N α : ℝ) ≤ (N : ℝ) ^ (C / Real.log (Real.log N)) := by
  sorry

end OMA.S_mo_219587
