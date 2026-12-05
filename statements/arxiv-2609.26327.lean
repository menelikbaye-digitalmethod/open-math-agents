import Mathlib

/-!
# Fold point, saddle-node at the fold and singular Hopf locus in a tumour-immune model

Source: https://arxiv.org/abs/2609.26327, Lemma 2, Lemma 4 (the upper bound) and Corollary 5
(Timothy Earl Figueroa Lapuz and Martin Wechselberger, "Escape, Oscillatory Relapse or
Elimination: A Geometric Blow-up Analysis of a Tumour Model with Singular Bifurcations")

The paper studies a nondimensionalised tumour-immune model with positive parameters
`δ, β₁, β₂, γ₁, γ₂, α₂` and a supply rate `α₁`. On the effector-free slow manifold the reduced
planar system (5) has fast component `-f(M, C)` with
`f(M, C) = (M + δ) (β₂ M² - β₂ M + γ₂ C)`, and the flow on the nested one-dimensional
critical manifold `C = (β₂/γ₂) M (1 - M)` is governed, after desingularisation, by the cubic
`H(M) = (M - 1)(β₁ M - α₂ M + β₁ δ + γ₁ M² + δ γ₁ M) + α₁ γ₂ (M + δ)/β₂` (equations (7), (8)).

Three explicit results are formalized.

* Lemma 2: `(M, C) = (1/2, β₂/(4γ₂))` is a fold point of the layer problem of (5). As in the
  paper's proof, this is stated as the standard fold conditions with `C` as the bifurcation
  parameter: `f` and `∂f/∂M` vanish there, `∂f/∂C = γ₂ (δ + 1/2) ≠ 0` and
  `∂²f/∂M² = 2 β₂ (δ + 1/2) ≠ 0`.
* Lemma 4, upper bound: the saddle-node locus (10) is parametrised by `M` with
  `β₁(M) = α₂ + γ₁ - 2 M γ₁ - α₂ δ (δ + 1)/(M + δ)²`; at the fold `M = 1/2` this equals
  `β₁^upper = α₂/(4 (δ + 1/2)²)`. We also state what this value means: if the saddle-node
  conditions `H = 0`, `H' = 0` hold at `M = 1/2`, then `β₁ = β₁^upper`.
* Corollary 5: the equilibrium condition `H(1/2) = 0` holds exactly when
  `α₁ = β₂ (2β₁ - 2α₂ + γ₁ + 4β₁δ + 2δγ₁)/(4γ₂ (2δ + 1))`, the singular Andronov-Hopf locus (11).

Modelling notes. Partial derivatives are `deriv` of the corresponding one-variable sections.
Only these algebraic statements are formalized: the dynamical interpretation (SNIC and singular
Hopf bifurcations, the lower bound of Lemma 4, canard explosion) and the paper's conjecture on
a singular transcritical Bogdanov-Takens point are not part of this statement. The parameters
`β₁, α₁` are arbitrary reals here, since no sign condition on them is needed.
-/

namespace OMA.S_arxiv_2609_26327

/-- The scalar factor `f₀⁽¹⁾(M, C) = (M + δ)(β₂ M² - β₂ M + γ₂ C)` of the reduced vector field (5)
on the effector-free slow manifold. -/
noncomputable def f (δ β₂ γ₂ M C : ℝ) : ℝ :=
  (M + δ) * (β₂ * M ^ 2 - β₂ * M + γ₂ * C)

/-- The desingularised reduced vector field `H(M)` of equations (7) and (8). -/
noncomputable def H (δ β₁ β₂ γ₁ γ₂ α₁ α₂ M : ℝ) : ℝ :=
  (M - 1) * (β₁ * M - α₂ * M + β₁ * δ + γ₁ * M ^ 2 + δ * γ₁ * M) + α₁ * γ₂ * (M + δ) / β₂

/-- The `β₁`-component of the saddle-node locus (10), parametrised by `M`. -/
noncomputable def snBeta (δ γ₁ α₂ M : ℝ) : ℝ :=
  α₂ + γ₁ - 2 * M * γ₁ - α₂ * δ * (δ + 1) / (M + δ) ^ 2

/-- Lemma 2 (fold conditions at `(1/2, β₂/(4γ₂))`), the upper bound of Lemma 4 and
Corollary 5 (the singular Andronov-Hopf locus). -/
theorem main : ∀ δ β₂ γ₂ α₂ γ₁ β₁ α₁ : ℝ, 0 < δ → 0 < β₂ → 0 < γ₂ → 0 < α₂ → 0 < γ₁ →
    (f δ β₂ γ₂ (1 / 2) (β₂ / (4 * γ₂)) = 0 ∧
      deriv (fun M => f δ β₂ γ₂ M (β₂ / (4 * γ₂))) (1 / 2) = 0 ∧
      deriv (fun C => f δ β₂ γ₂ (1 / 2) C) (β₂ / (4 * γ₂)) = γ₂ * (δ + 1 / 2) ∧
      γ₂ * (δ + 1 / 2) ≠ 0 ∧
      deriv (deriv (fun M => f δ β₂ γ₂ M (β₂ / (4 * γ₂)))) (1 / 2) = 2 * β₂ * (δ + 1 / 2) ∧
      2 * β₂ * (δ + 1 / 2) ≠ 0) ∧
    (snBeta δ γ₁ α₂ (1 / 2) = α₂ / (4 * (δ + 1 / 2) ^ 2) ∧
      (H δ β₁ β₂ γ₁ γ₂ α₁ α₂ (1 / 2) = 0 →
        deriv (H δ β₁ β₂ γ₁ γ₂ α₁ α₂) (1 / 2) = 0 →
        β₁ = α₂ / (4 * (δ + 1 / 2) ^ 2))) ∧
    (H δ β₁ β₂ γ₁ γ₂ α₁ α₂ (1 / 2) = 0 ↔
      α₁ = β₂ * (2 * β₁ - 2 * α₂ + γ₁ + 4 * β₁ * δ + 2 * δ * γ₁) / (4 * γ₂ * (2 * δ + 1))) := by
  sorry

end OMA.S_arxiv_2609_26327
