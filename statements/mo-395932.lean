import Mathlib

/-!
# On Sobolev's inequality for weakly conformal maps

Source: https://mathoverflow.net/questions/395932

The question asks whether, for weakly conformal maps `u ∈ W^{2,p}(B², ℝⁿ)` with
`1 < p < 2`, the Sobolev inequality
`‖∇ u‖_{L^{2p/(2-p)}(B²)} ≤ C_p ‖u‖_{W^{2,p}(B², ℝⁿ)}`
holds with a constant `C_p` that remains bounded as `p → 2⁻`.

Conventions taken here:
* `B2` is the unit open ball `Metric.ball 0 1` in `EuclideanSpace ℝ (Fin 2)`.
* Weak conformality on `B2` is expressed via the partial derivatives in the
  standard coordinate directions `e₀ = EuclideanSpace.single 0 1` and
  `e₁ = EuclideanSpace.single 1 1`: `‖∂₀ u(x)‖ = ‖∂₁ u(x)‖` and
  `⟪∂₀ u(x), ∂₁ u(x)⟫ = 0`.
* `w2pNorm u p` is the sum of the `Lᵖ(B2)` norms of `u`, `fderiv ℝ u`, and
  `fderiv ℝ (fderiv ℝ u)` with respect to `volume.restrict B2`.
* `main` asserts that for every `n ≥ 2`, there exist `p₀ < 2` and `C : ℝ` such
  that the inequality holds with constant `C` for all `p ∈ (max 1 p₀, 2)` and
  all `C²` weakly conformal `u` of finite `W^{2,p}` norm. Since `C²` maps lie in
  `W^{2,p}`, refuting this stronger-hypothesis claim also refutes the full
  `W^{2,p}` statement.
-/

namespace OMA.S_mo_395932

open MeasureTheory

/-- The unit open ball `B²` in `ℝ²`. -/
abbrev B2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball 0 1

/-- A map `u : ℝ² → ℝⁿ` is weakly conformal on `B2` if its directional
derivatives along the two coordinate axes have equal norm and are orthogonal
at every point of `B2`. -/
def IsWeaklyConformal {n : ℕ} (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∀ x ∈ B2,
    ‖fderiv ℝ u x (EuclideanSpace.single 0 1)‖ =
        ‖fderiv ℝ u x (EuclideanSpace.single 1 1)‖ ∧
      inner ℝ (fderiv ℝ u x (EuclideanSpace.single 0 1))
          (fderiv ℝ u x (EuclideanSpace.single 1 1)) = 0

/-- The `W^{2,p}(B2)` norm of `u`, defined as the sum of the `Lᵖ` norms of `u`,
its first Fréchet derivative, and its second Fréchet derivative on `B2`. -/
noncomputable def w2pNorm {n : ℕ} (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin n))
    (p : ℝ) : ENNReal :=
  eLpNorm u (ENNReal.ofReal p) (volume.restrict B2) +
    eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) (volume.restrict B2) +
    eLpNorm (fderiv ℝ (fderiv ℝ u)) (ENNReal.ofReal p) (volume.restrict B2)

/-- Claim: for all `n ≥ 2`, the Sobolev constant for weakly conformal maps in
`W^{2,p}(B², ℝⁿ)` remains bounded as `p → 2⁻`. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∃ p₀ < (2 : ℝ), ∃ C : ℝ,
      ∀ p ∈ Set.Ioo (max 1 p₀) 2,
        ∀ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin n),
          ContDiffOn ℝ 2 u B2 →
          w2pNorm u p < ⊤ →
          IsWeaklyConformal u →
          eLpNorm (fderiv ℝ u) (ENNReal.ofReal (2 * p / (2 - p))) (volume.restrict B2) ≤
            ENNReal.ofReal C * w2pNorm u p := by
  sorry

end OMA.S_mo_395932
