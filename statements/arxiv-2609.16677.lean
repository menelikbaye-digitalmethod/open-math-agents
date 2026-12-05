import Mathlib

namespace OMA.S_arxiv_2609_16677

/-- The divergence of the vector field after scaling by the reciprocal of (y^m). -/
noncomputable def weightedDivergence (m : ℝ) (Φ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun u => Φ u y / y ^ m) x + deriv (fun v => -x * v / v ^ m) y

/-- Proposition 3.1 of E. Chan-López, A. Martín-Ruiz and J. M. Paulin Fuentes,
*Newton geometry of Bogdanov–Takens degeneracies in integrable dilatonic models:
invariant divisors and boundary multiplicity* (https://arxiv.org/abs/2609.16677),
on the real chart (y>0). It characterizes the planar fields with
(dot y=-xy) and integrating factor (y^{-m}), and gives the two partial
derivatives of their explicit first integral. -/
theorem main :
    ∀ (m : ℝ) (Φ : ℝ → ℝ → ℝ),
      (∀ y > 0, Differentiable ℝ (fun x => Φ x y)) →
      ((∀ x y : ℝ, 0 < y → weightedDivergence m Φ x y = 0) ↔
        ∃ ψ : ℝ → ℝ, ∀ x y : ℝ, 0 < y → Φ x y = (1 - m) / 2 * x ^ 2 + ψ y) ∧
      ∀ (ψ : ℝ → ℝ), ContinuousOn ψ (Set.Ioi 0) →
        ∀ x y : ℝ, 0 < y →
          let I := fun u v : ℝ => u ^ 2 / 2 * v ^ (1 - m) +
            ∫ s in (1 : ℝ)..v, ψ s * s ^ (-m)
          HasDerivAt (fun u => I u y) (x * y / y ^ m) x ∧
          HasDerivAt (fun v => I x v) (((1 - m) / 2 * x ^ 2 + ψ y) / y ^ m) y := by
  sorry

end OMA.S_arxiv_2609_16677
