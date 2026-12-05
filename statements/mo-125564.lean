import Mathlib

/-!
# A trigonometric Cauchy determinant identity, sizes 2 and 3

Source: https://mathoverflow.net/questions/125564
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question quotes the trigonometric analogue of the Cauchy determinant formula
`det (1 / (2 cos (mu_i - nu_j))) = prod_{i<j} 2 sin (mu_i - mu_j) * prod_{i<j} 2 sin (nu_i - nu_j)
  / prod_{i,j} 2 cos (mu_i - nu_j)`.
Checking it numerically shows that, as written, it holds only up to the sign
`(-1)^(n (n - 1) / 2)` (for n = 2 and n = 3 the two sides differ by a sign; for n = 4
they agree). We therefore formalize the CORRECTED version, in which the first product
uses `sin (mu_j - mu_i)` for `i < j`:
`det (1 / (2 cos (mu_i - nu_j))) = prod_{i<j} 2 sin (mu_j - mu_i) * prod_{i<j} 2 sin (nu_i - nu_j)
  / prod_{i,j} 2 cos (mu_i - nu_j)`.
Only the cases n = 2 and n = 3 are formalized (real angles, all cosines of differences
nonzero); the identity for general n is not formalized. The question's further remarks
about Haar measures on U(n) are not formalized.
-/

namespace OMA.S_mo_125564

/-- The corrected trigonometric Cauchy determinant identity for size `n`. -/
def CauchyTrig (n : ℕ) : Prop :=
  ∀ μ ν : Fin n → ℝ, (∀ i j, Real.cos (μ i - ν j) ≠ 0) →
    (Matrix.of fun i j : Fin n => 1 / (2 * Real.cos (μ i - ν j))).det =
      (∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
          2 * Real.sin (μ p.2 - μ p.1)) *
        (∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
          2 * Real.sin (ν p.1 - ν p.2)) /
        ∏ p : Fin n × Fin n, 2 * Real.cos (μ p.1 - ν p.2)

theorem main : CauchyTrig 2 ∧ CauchyTrig 3 := by
  sorry

end OMA.S_mo_125564
