import Mathlib

/-!
# Pointwise convergence of kernels of Hilbert-Schmidt operators

Source: https://mathoverflow.net/questions/409445
Credit: @Aryan-Poonacha

Given a sequence of Hilbert-Schmidt operators $(T_N)_{N\geq 1}$ from $L^2(\mathbb{R}^d)$ to itself such that the Hilbert-Schmidt norm is uniformly bounded and such that $(T_N)_{N\geq 1}$ converges in operator norm to a Hilbert-Schmidt operator $T$, is it true that the kernels $T_N(x,y)$ always admit a subsequence that converges almost everywhere to the kernel $T(x,y)$?

The question had no accepted answer on 2026-11-29. The negative answer and its
proof are this submission's own. The later request for techniques for a diagonal
Fourier-series construction is left out.

Use the square-integrable kernel representation of Hilbert-Schmidt operators.
The squared Hilbert-Schmidt norm is the integral of the squared kernel modulus.
Operator-norm convergence is expressed by uniform squared-norm estimates on
Schwartz test functions, a dense subspace of complex L². Every square-integrable
kernel defines a bounded operator there and on its completion. Index n stands
for the source's N = n + 1.
-/

namespace OMA.S_mo_409445

open MeasureTheory Filter
open scoped Topology SchwartzMap

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem main :
    ¬ ∀ (d : ℕ) (_ : 0 < d) (K : ℕ → Space d × Space d → ℂ)
        (L : Space d × Space d → ℂ),
      (∀ n, MemLp (K n) 2 volume) → MemLp L 2 volume →
      (∃ C : ℝ, ∀ n, (∫ z, ‖K n z‖ ^ 2) ≤ C) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f : 𝓢(Space d, ℂ),
        (∫ x, ‖∫ y, (K n (x, y) - L (x, y)) * f y‖ ^ 2) ≤ ε * ∫ y, ‖f y‖ ^ 2) →
      ∃ s : ℕ → ℕ, StrictMono s ∧
        ∀ᵐ z ∂volume, Tendsto (fun n => K (s n) z) atTop (𝓝 (L z)) := by
  sorry

end OMA.S_mo_409445
