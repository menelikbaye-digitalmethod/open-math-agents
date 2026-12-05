import Mathlib

/-!
# Uniform weighted tails of an unconditionally convergent series

Rafik Karkri and Samir Kabbaj, *A New Crossnorm That Preserves Unconditional Bases in
Banach Spaces*, Section 3, Lemma 1.
https://arxiv.org/abs/2506.22522

A Banach-space series converges unconditionally exactly when the finite weighted sums
in its tails tend uniformly to zero over all scalars of norm at most one.
Summability in Mathlib is convergence over the net of finite subsets. The index n
represents the paper's positive index n + 1.
-/

namespace OMA.S_arxiv_2506_22522

open scoped BigOperators

theorem main : ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] (z : ℕ → E),
    Summable z ↔ ∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ (A : Finset ℕ),
      (∀ m ∈ A, M ≤ m) → ∀ c : ℕ → 𝕜,
      (∀ m ∈ A, ‖c m‖ ≤ 1) → ‖∑ m ∈ A, c m • z m‖ < ε := by
  sorry

end OMA.S_arxiv_2506_22522
