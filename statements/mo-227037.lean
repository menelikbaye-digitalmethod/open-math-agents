import Mathlib

/-!
# Spectral gap of two step Markov chain

Source: https://mathoverflow.net/questions/227037
Credit: @Aryan-Poonacha

The question: Suppose X_1, X_2, ... is a reversible Markov chain with state space of size k and
absolute spectral gap γ_*. What is the spectral gap of the (non-reversible) Markov chain
Y_1, Y_2, ..., where Y_i = (X_i, X_{i+1})? (Spectral gap of a non-reversible chain is defined as,
say that of its multiplicative reversibilization.)

Answer stated: the spectral gap of the pair chain is 0 when k ≥ 2 and 1 when k = 1. It does not
depend on γ_*.

How the question is encoded:
- The chain X: a stochastic matrix `P` on `Fin k`, with k ≥ 1, in detailed balance with a
  probability law `π` that is positive on every state.
- The chain Y: states are the pairs `(i, j)`, the step is `pairStep P`, and the stationary law is
  `μ(i, j) = π i * P i j`. Pairs with `P i j = 0` have mass 0 and enter every sum with weight 0.
- Spectral gap of the multiplicative reversibilization of a chain `K` with stationary law `μ`:
  `multRevGap μ K`, one minus the largest value of `‖K f‖² / ‖f‖²` in `L²(μ)` over mean-zero `f`.
  Here `‖K f‖² = ⟨K̃ K f, f⟩` with `K̃` the time reversal, so the supremum is the second largest
  eigenvalue of `K̃ K`, which has the same eigenvalues as the reversibilization `K K̃`.
- With one state the only mean-zero function is 0, the supremum is 0 and the gap is 1.
- `γ` is the absolute spectral gap γ_* of X, written with the same quantity: for a reversible `P`,
  `1 - multRevGap π P` is the square of the second largest absolute value of an eigenvalue of `P`.
  It is named only because the question names it; the answer does not use it.

There are no asks left out.

The question had no answer and no accepted answer when read (2026-11-29 UTC). The answer and the
proof given for this statement are this submission's own, not taken from the source.
-/

namespace OMA.S_mo_227037

/-- The spectral gap of the multiplicative reversibilization of the transition matrix `K` with
stationary law `μ`: one minus the largest value of `‖K f‖² / ‖f‖²` in `L²(μ)` over the functions
`f` of mean zero (a quotient with zero denominator counts as `0`). -/
noncomputable def multRevGap {ι : Type*} [Fintype ι] (μ : ι → ℝ) (K : Matrix ι ι ℝ) : ℝ :=
  1 - sSup {r : ℝ | ∃ f : ι → ℝ, (∑ i, μ i * f i) = 0 ∧
    r = (∑ i, μ i * (∑ j, K i j * f j) ^ 2) / (∑ i, μ i * (f i) ^ 2)}

/-- The transition matrix of the pair chain `Y_i = (X_i, X_{i+1})`: from `(i, j)` it moves to
`(j, l)` with probability `P j l`. -/
def pairStep {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ :=
  fun e d => if e.2 = d.1 then P e.2 d.2 else 0

theorem main : ∀ (k : ℕ), 0 < k → ∀ (P : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → ℝ) (γ : ℝ),
    (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) →
    (∀ i, 0 < π i) → ∑ i, π i = 1 →
    (∀ i j, π i * P i j = π j * P j i) →
    γ = 1 - Real.sqrt (1 - multRevGap π P) →
    multRevGap (fun e : Fin k × Fin k => π e.1 * P e.1 e.2) (pairStep P) =
      (if k = 1 then 1 else 0) := by
  sorry

end OMA.S_mo_227037
