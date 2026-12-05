import Mathlib

/-!
# Generalized log-concavity inequality

Source: https://arxiv.org/abs/2509.16868, Corollary `generalizedlogconcavity` (Matthew Harper,
Ben-Michael Kohli, Jiebo Song and Guillaume Tahar, "On some log-concavity properties of the
Alexander-Conway and Links-Gould invariants"): if `(aᵢ)_{i ∈ ℤ}` is a log-concave sequence of
non-negative real numbers with no internal zeros, then `a_{i-k} a_{i+k} ≤ aᵢ²` for all
`i, k ∈ ℤ`.

Conventions: log-concave means `a_{i-1} a_{i+1} ≤ aᵢ²` for every `i`; no internal zeros means
that `aⱼ ≠ 0` whenever `i < j < k` with `aᵢ ≠ 0` and `a_k ≠ 0`.

Not stated: the paper's conjectures and results on the Alexander–Conway and Links–Gould
polynomials of alternating links.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2509_16868

/-- A non-negative log-concave sequence on `ℤ` with no internal zeros satisfies
`a_{i-k} a_{i+k} ≤ aᵢ²` for all `i, k`. -/
theorem main : ∀ a : ℤ → ℝ, (∀ i, 0 ≤ a i) → (∀ i, a (i - 1) * a (i + 1) ≤ a i ^ 2) →
    (∀ i j k : ℤ, i < j → j < k → a i ≠ 0 → a k ≠ 0 → a j ≠ 0) →
    ∀ i k : ℤ, a (i - k) * a (i + k) ≤ a i ^ 2 := by
  sorry

end OMA.S_arxiv_2509_16868
