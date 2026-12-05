import Mathlib

/-!
# When a Ramanujan sum attains its maximal modulus

Source: https://arxiv.org/abs/2305.12007, Proposition 6 (Sheila Sundaram,
"Ramanujan sums and rectangular power sums")

For positive integers d and r let c_d(r) be the Ramanujan sum, the sum of the r-th powers of
all primitive d-th roots of unity. Then |c_d(r)| ≤ φ(d), with equality if and only if either
r = k d for some integer k ≥ 1, or d is even and r = (2k - 1) d/2 for some integer k ≥ 1.
-/

namespace OMA.S_arxiv_2305_12007

theorem main : ∀ d r : ℕ, 0 < d → 0 < r →
    ‖∑ ζ ∈ primitiveRoots d ℂ, ζ ^ r‖ ≤ (d.totient : ℝ) ∧
    (‖∑ ζ ∈ primitiveRoots d ℂ, ζ ^ r‖ = (d.totient : ℝ) ↔
      (∃ k : ℕ, 1 ≤ k ∧ r = k * d) ∨
      (Even d ∧ ∃ k : ℕ, 1 ≤ k ∧ r = (2 * k - 1) * (d / 2))) := by
  sorry

end OMA.S_arxiv_2305_12007
