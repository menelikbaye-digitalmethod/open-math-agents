import Mathlib

/-!
# Pillai's problem on Gaussian lines: g_L ≥ 7

Source: https://arxiv.org/abs/2207.00045 (Lenny Jones and others, "Extending a problem of
Pillai to Gaussian lines"), the result "g_L ≥ 7 for every Gaussian line L" of the abstract
(proved in Section 4 of the paper; it also follows from Ghorpade and Ram).

A Gaussian line is a line in ℂ through two Gaussian integers. As in Section 2 of the paper,
its Gaussian integers are exactly α_k = α₀ + kδ (k ∈ ℤ) for some α₀ ∈ ℤ[i] and some
δ = c + di with gcd(c, d) = 1, and the line is primitive (contains two coprime Gaussian
integers) if and only if α₀ and δ are coprime in ℤ[i]. The number g_L is the smallest n ≥ 2
such that some n consecutive Gaussian integers α_{k+1}, …, α_{k+n} on L contain no term
coprime to all the others. So g_L ≥ 7 says: every run of at most 6 consecutive Gaussian
integers on a primitive Gaussian line contains a term coprime to all the other terms of the
run. This file states that, for runs starting at any index k ∈ ℤ.

The other results of the paper (existence of G_L, the classification of lines with g_L = 7,
lines with g_L ≥ 260000) and its conjecture that g_L and G_L are unbounded are not part of
this statement.
-/

namespace OMA.S_arxiv_2207_00045

/-- The Gaussian integer α_k = α₀ + kδ on the Gaussian line determined by α₀ and δ. -/
def pt (α₀ δ : GaussianInt) (k : ℤ) : GaussianInt := α₀ + δ * k

theorem main : ∀ α₀ δ : GaussianInt, Int.gcd δ.re δ.im = 1 → IsCoprime α₀ δ →
    ∀ (k : ℤ) (n : ℕ), 1 ≤ n → n ≤ 6 →
      ∃ i < n, ∀ j < n, j ≠ i → IsCoprime (pt α₀ δ (k + i)) (pt α₀ δ (k + j)) := by
  sorry

end OMA.S_arxiv_2207_00045
