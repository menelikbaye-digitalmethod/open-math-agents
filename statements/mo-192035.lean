import Mathlib

/-!
# Scaling a positive sequence does not change its entropy

For positive numbers `a_1 < ... < a_m` the question defines the probability vector
`p_i = a_i / (a_1 + ... + a_m)` and the entropy `H(A, m) = - Σ p_i log₂ p_i`. It then states
that for `k > 0` the scaled collection `B = {k a_i}` has `H(B, m) = H(A, m)`, because scaling
fixes the probability distribution.

Formalized here: exactly this stated scaling identity, for an arbitrary real positive vector
`a : Fin m → ℝ` (not only increasing integers) and real `k > 0`, with entropy computed as
`-Σ p_i log₂ p_i` over the `m` indices (the question's sum index starts at `0`; this
off-by-one in the question is not reproduced). The open part of the question (other
transformations that preserve entropy) is NOT formalized.

Source: https://mathoverflow.net/questions/192035
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_192035

/-- Entropy `-Σ p_i log₂ p_i` of the distribution `p_i = a_i / Σ_j a_j`. -/
noncomputable def entropy {m : ℕ} (a : Fin m → ℝ) : ℝ :=
  -∑ i, (a i / ∑ j, a j) * Real.logb 2 (a i / ∑ j, a j)

theorem main : ∀ (m : ℕ) (a : Fin m → ℝ), (∀ i, 0 < a i) → ∀ k : ℝ, 0 < k →
    entropy (fun i => k * a i) = entropy a := by sorry

end OMA.S_mo_192035
