import Mathlib

/-!
# The invariant density of a simple two-interval alternating N-expansion and its normalising constant

Source: https://arxiv.org/abs/2112.04275, Corollary 4.2 together with the normalising constant of
Theorem 4.1 (Karma Dajani and Niels Langeveld, "Alternating N-expansions")

For a simple system on Ω = [a₁, a₁+1) ∪ [a₂, a₂+1) with numerator N, Theorem 4.1 gives the
invariant measure of the natural extension on
X = [a₁, a₁+1) × [a₂, a₂+1] ∪ [a₂, a₂+1) × [a₁, a₁+1] as C times the planar density
N / (N + x y)², where C⁻¹, the integral of that density over X, equals
2 ln(1 + N / ((N + a₁(a₂+1)) (N + a₂(a₁+1)))). Corollary 4.2 projects to the first coordinate:
the invariant density of T is C times (a₂+1)/(N + (a₂+1)x) − a₂/(N + a₂x) on [a₁, a₁+1), and the
same with a₁ and a₂ exchanged on [a₂, a₂+1).

Formalized here, for all natural numbers a₁, a₂ (zero allowed, as in the paper) and N > 0:
1. the first-coordinate marginal of the planar density over the fibre [a₂, a₂+1] is the density of
   Corollary 4.2 (the statement is quantified over all a₁, a₂, so this covers both pieces of Ω);
2. the integral of the planar density over one rectangle [a₁, a₁+1] × [a₂, a₂+1] is
   ln(1 + N / ((N + a₁(a₂+1)) (N + a₂(a₁+1))));
3. the integral over X (the two rectangles) is twice that logarithm, the value of C⁻¹ in
   Theorem 4.1;
4. the density of Corollary 4.2 has total mass C⁻¹ over Ω, so C normalises it.

Modelling notes. Integrals are interval integrals; the iterated integral is taken in the order
dy dx as in the paper. The half-open sides of the rectangles do not affect the integrals. The
identities do not use the divisibility conditions defining a simple system nor a₁ ≠ a₂, so they
are stated without them, and the marginal is stated for every real x ≥ 0. The invariance of the
measure under the natural extension map (the rest of Theorem 4.1) is not part of this statement.
-/

namespace OMA.S_arxiv_2112_04275

/-- The planar density N / (N + x y)² of Theorem 4.1. -/
noncomputable def planarDensity (N : ℕ) (x y : ℝ) : ℝ := (N : ℝ) / ((N : ℝ) + x * y) ^ 2

/-- The density of Corollary 4.2 on the piece of Ω whose fibre is [a, a+1]. -/
noncomputable def marginal (N a : ℕ) (x : ℝ) : ℝ :=
  ((a : ℝ) + 1) / ((N : ℝ) + ((a : ℝ) + 1) * x) - (a : ℝ) / ((N : ℝ) + (a : ℝ) * x)

/-- Half of the constant C⁻¹ of Theorem 4.1. -/
noncomputable def logConst (N a₁ a₂ : ℕ) : ℝ :=
  Real.log (1 + (N : ℝ) /
    (((N : ℝ) + (a₁ : ℝ) * ((a₂ : ℝ) + 1)) * ((N : ℝ) + (a₂ : ℝ) * ((a₁ : ℝ) + 1))))

theorem main : ∀ a₁ a₂ N : ℕ, 0 < N →
    (∀ x : ℝ, 0 ≤ x →
      ∫ y in (a₂ : ℝ)..(a₂ : ℝ) + 1, planarDensity N x y = marginal N a₂ x) ∧
    (∫ x in (a₁ : ℝ)..(a₁ : ℝ) + 1, ∫ y in (a₂ : ℝ)..(a₂ : ℝ) + 1, planarDensity N x y)
      = logConst N a₁ a₂ ∧
    ((∫ x in (a₁ : ℝ)..(a₁ : ℝ) + 1, ∫ y in (a₂ : ℝ)..(a₂ : ℝ) + 1, planarDensity N x y) +
      ∫ x in (a₂ : ℝ)..(a₂ : ℝ) + 1, ∫ y in (a₁ : ℝ)..(a₁ : ℝ) + 1, planarDensity N x y)
      = 2 * logConst N a₁ a₂ ∧
    ((∫ x in (a₁ : ℝ)..(a₁ : ℝ) + 1, marginal N a₂ x) +
      ∫ x in (a₂ : ℝ)..(a₂ : ℝ) + 1, marginal N a₁ x) = 2 * logConst N a₁ a₂ := by
  sorry

end OMA.S_arxiv_2112_04275
