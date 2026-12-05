import Mathlib

/-!
# Distributional convergence of f (K^ε - K^ε * G^ε)

Source: https://mathoverflow.net/questions/419103 (Jakob Möller, 28 March 2022).
Credit: @Andyi955

Let `f ∈ W^{1, 12/5}(ℝ³)` (time-independent), let `K^ε` be uniformly bounded in
`L¹ ∩ L^{7/5}(ℝ³)` (allowing optional time dependence uniformly in `t ∈ ℝ`, which
strictly generalizes a time-independent family `K^ε(x)`), and let `K̃^ε := K^ε * G^ε`
where `G^ε(x) := (π ε)^{-3/2} exp(-|x|² / ε)` is the 3D heat / Gaussian kernel.
The question asks whether `f(x) (K^ε - K̃^ε) → 0` in `D'(ℝ × ℝ³)` as `ε → 0⁺`,
i.e., whether for every smooth compactly supported test function `φ ∈ C_c^∞(ℝ × ℝ³)`,
`∬ f(x) (K^ε - K̃^ε) φ dx dt → 0` as `ε → 0⁺`.

Conventions:
* `R3` is `EuclideanSpace ℝ (Fin 3)` with its standard Euclidean norm and Lebesgue measure `volume`.
* `InSobolevW1 p f` is the standard distributional Sobolev space `W^{1, p}(ℝ³)`: `f ∈ L^p(ℝ³)`
  together with weak partial derivatives `g i ∈ L^p(ℝ³)` for each coordinate `i : Fin 3`.
* Smooth compactly supported test functions are modeled by `ContDiff ℝ (⊤ : ℕ∞)` and
  `HasCompactSupport`.
-/

namespace OMA.S_mo_419103

open MeasureTheory Filter Topology

/-- Three-dimensional Euclidean space `ℝ³` with standard Euclidean norm and Lebesgue measure. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Distributional Sobolev space `W^{1, p}(ℝ³)`: `f ∈ L^p(ℝ³)` with weak partial derivatives
`g i ∈ L^p(ℝ³)` satisfying integration by parts against all `ψ ∈ C_c^∞(ℝ³)`. -/
def InSobolevW1 (p : ENNReal) (f : R3 → ℝ) : Prop :=
  MemLp f p volume ∧
  ∃ g : Fin 3 → R3 → ℝ,
    (∀ i, MemLp (g i) p volume) ∧
    ∀ (i : Fin 3) (ψ : R3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x, f x * fderiv ℝ ψ x (EuclideanSpace.single i 1) = - ∫ x, g i x * ψ x

/-- The 3D Gaussian heat kernel `G^ε(x) = (π ε)^{-3/2} exp(-|x|² / ε)`. -/
noncomputable def gaussianKernel (ε : ℝ) (x : R3) : ℝ :=
  (Real.pi * ε) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2) / ε)

/-- Spatial convolution `(K * G^ε)(x) = ∫ K(y) G^ε(x - y) dy`. -/
noncomputable def spatialConv (K : R3 → ℝ) (ε : ℝ) (x : R3) : ℝ :=
  ∫ y : R3, K y * gaussianKernel ε (x - y)

/-- For every `f ∈ W^{1, 12/5}(ℝ³)` and every family `K^ε` uniformly bounded in
`L¹ ∩ L^{7/5}(ℝ³)`, `f(x) (K^ε - K^ε * G^ε) → 0` in `D'(ℝ × ℝ³)` as `ε → 0⁺`. -/
theorem main :
    ∀ (f : R3 → ℝ), InSobolevW1 ((12 : ENNReal) / 5) f →
    ∀ (K : ℝ → ℝ → R3 → ℝ),
      (∀ ε, 0 < ε → AEStronglyMeasurable (Function.uncurry (K ε)) volume) →
      (∃ M : ENNReal, M ≠ ⊤ ∧ ∀ ε, 0 < ε → ∀ t : ℝ,
        eLpNorm (K ε t) 1 volume ≤ M ∧ eLpNorm (K ε t) ((7 : ENNReal) / 5) volume ≤ M) →
    ∀ (φ : ℝ × R3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      Tendsto
        (fun ε => ∫ p : ℝ × R3,
          f p.2 * (K ε p.1 p.2 - spatialConv (K ε p.1) ε p.2) * φ p)
        (𝓝[>] 0) (𝓝 0) := by
  sorry

end OMA.S_mo_419103
