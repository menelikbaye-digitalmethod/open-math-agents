import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Cauchy's Surface Area Formula (Average Shadow Area of Any Convex Shape)

Source: https://mathoverflow.net/questions/328366 (Betydlig, 18 April 2019).

For a sphere in `ℝ³`, its surface area is `4` times the area of its orthogonal projection (shadow).
Cauchy's surface area formula generalizes this to every convex body `K ⊆ ℝ³`: the average shadow
area of `K` over all uniformly distributed projection directions on `S²` equals `SurfaceArea(K) / 4`.
More generally, in `ℝⁿ` (`n ≥ 2`), the average `(n - 1)`-dimensional shadow volume equals
`(Γ(n / 2) / (2 √π · Γ((n + 1) / 2))) · SurfaceArea(K)` (recovering Barbier's `1 / π` for `n = 2`
and Cauchy's `1 / 4` for `n = 3`).

We represent the uniform direction on `Sⁿ⁻¹` cleanly as `unitDir g = g / ‖g‖₂` where
`g ~ 𝒩(0, Iₙ)` (`stdGaussianPi n`), which is rotation-invariant without needing manifold measures.
This file formalizes:
1. **Fundamental direction-average identity (`n ≥ 2`):**
   `∫ g, |⟨ν, unitDir g⟩| ∂stdGaussianPi n = Γ(n / 2) / (√π · Γ((n + 1) / 2))` for every unit
   vector `ν`, specializing to `2 / π` (`n = 2`) and `1 / 2` (`n = 3`).
2. **General `n`-dimensional Cauchy surface area formula (`n ≥ 2`):**
   For every finite Borel surface-area measure `σ` supported on the unit sphere `{ν | norm2 ν = 1}`,
   `∫ g, shadowVol σ (unitDir g) ∂stdGaussianPi n = (Γ(n / 2) / (2 √π · Γ((n + 1) / 2))) · σ(Sⁿ⁻¹)`,
   specializing to `(1 / 4) · σ(S²)` (`n = 3`) and `(1 / π) · σ(S¹)` (`n = 2`, Barbier).
3. **Polytope front-face identity & exact average shadow area:**
   For any convex polytope with face areas `A k ≥ 0` and outward unit normals `ν k` satisfying
   Minkowski's closure condition `∑ k, A k • ν k = 0`, the front-face shadow area equals
   `(1 / 2) * ∑ k, A k * |⟨ν k, u⟩|` for every `u`, and its average over `S²` equals
   `(1 / 4) * polytopeSurfaceArea A`.
4. **Direct spherical-coordinate verification in `ℝ³` & unit cube example:**
   Direct spherical integral `(1 / (4π)) ∫₀^{2π} ∫₀^π |cos θ| sin θ dθ dφ = 1 / 2`, and the
   unit cube in `ℝ³` with surface area `6` and average shadow area `3 / 2`.
-/

namespace OMA.S_mo_328366

open MeasureTheory

/-- Euclidean 2-norm on `Fin n → ℝ`. -/
noncomputable def norm2 {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (x i) ^ 2)

/-- Projection of a vector `g : Fin n → ℝ` onto the unit sphere `g / ‖g‖₂`. -/
noncomputable def unitDir {n : ℕ} (g : Fin n → ℝ) : Fin n → ℝ :=
  fun i => g i / norm2 g

/-- The standard `n`-dimensional Gaussian probability measure `𝒩(0, Iₙ)` on `Fin n → ℝ`. -/
noncomputable def stdGaussianPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1

/-- The `(n - 1)`-dimensional shadow volume (orthogonal projection volume) in direction `u` of a
convex body whose surface-area measure on `Sⁿ⁻¹` is `σ`:
`(1 / 2) * ∫ ν, |⟨ν, u⟩| ∂σ`. -/
noncomputable def shadowVol {n : ℕ} (σ : Measure (Fin n → ℝ)) (u : Fin n → ℝ) : ℝ :=
  (1 / 2) * ∫ ν, |∑ i : Fin n, ν i * u i| ∂σ

/-- The front-face shadow area of a convex polytope with face areas `A` and outward unit normals `ν`
when projected along direction `u`. -/
noncomputable def polytopeShadow {n m : ℕ} (A : Fin m → ℝ) (ν : Fin m → Fin n → ℝ)
    (u : Fin n → ℝ) : ℝ :=
  open Classical in
  ∑ k : Fin m, if 0 < ∑ i : Fin n, ν k i * u i then A k * (∑ i : Fin n, ν k i * u i) else 0

/-- Total surface area of a polytope with face areas `A`. -/
def polytopeSurfaceArea {m : ℕ} (A : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m, A k

/-- Standard spherical-coordinate parametrization of the unit sphere `S² ⊆ ℝ³`. -/
noncomputable def uSph (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- Face areas of the unit cube `[0, 1]³` (six unit square faces). -/
def unitCubeAreas : Fin 6 → ℝ := fun _ => 1

/-- Outward unit normals of the six faces of the unit cube `[0, 1]³`. -/
def unitCubeNormals : Fin 6 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

/-- Complete Cauchy surface area theorem package answering MO 328366. -/
theorem main :
    (∀ {n : ℕ}, 2 ≤ n → ∀ ν : Fin n → ℝ, norm2 ν = 1 →
      ∫ g, |∑ i : Fin n, ν i * unitDir g i| ∂stdGaussianPi n =
        Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2))) ∧
    (∀ ν : Fin 2 → ℝ, norm2 ν = 1 →
      ∫ g, |∑ i : Fin 2, ν i * unitDir g i| ∂stdGaussianPi 2 = 2 / Real.pi) ∧
    (∀ ν : Fin 3 → ℝ, norm2 ν = 1 →
      ∫ g, |∑ i : Fin 3, ν i * unitDir g i| ∂stdGaussianPi 3 = 1 / 2) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ (σ : Measure (Fin n → ℝ)) [IsFiniteMeasure σ],
      σ {ν | norm2 ν ≠ 1} = 0 →
      ∫ g, shadowVol σ (unitDir g) ∂stdGaussianPi n =
        (Real.Gamma ((n : ℝ) / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2))) *
          (σ Set.univ).toReal) ∧
    (∀ (σ : Measure (Fin 3 → ℝ)) [IsFiniteMeasure σ],
      σ {ν | norm2 ν ≠ 1} = 0 →
      ∫ g, shadowVol σ (unitDir g) ∂stdGaussianPi 3 = (1 / 4) * (σ Set.univ).toReal) ∧
    (∀ (σ : Measure (Fin 2 → ℝ)) [IsFiniteMeasure σ],
      σ {ν | norm2 ν ≠ 1} = 0 →
      ∫ g, shadowVol σ (unitDir g) ∂stdGaussianPi 2 = (1 / Real.pi) * (σ Set.univ).toReal) ∧
    (∀ {n m : ℕ}, 2 ≤ n → ∀ (A : Fin m → ℝ) (ν : Fin m → Fin n → ℝ),
      (∀ k, 0 ≤ A k) → (∀ k, norm2 (ν k) = 1) → (∀ i, ∑ k, A k * ν k i = 0) →
      (∀ u : Fin n → ℝ, polytopeShadow A ν u = (1 / 2) * ∑ k, A k * |∑ i, ν k i * u i|) ∧
      ∫ g, polytopeShadow A ν (unitDir g) ∂stdGaussianPi n =
        (Real.Gamma ((n : ℝ) / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2))) *
          polytopeSurfaceArea A) ∧
    (∀ {m : ℕ} (A : Fin m → ℝ) (ν : Fin m → Fin 3 → ℝ),
      (∀ k, 0 ≤ A k) → (∀ k, norm2 (ν k) = 1) → (∀ i, ∑ k, A k * ν k i = 0) →
      ∫ g, polytopeShadow A ν (unitDir g) ∂stdGaussianPi 3 =
        (1 / 4) * polytopeSurfaceArea A) ∧
    ((1 / (4 * Real.pi)) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ in (0 : ℝ)..Real.pi,
          |∑ i : Fin 3, (![0, 0, 1] : Fin 3 → ℝ) i * uSph θ φ i| * Real.sin θ = 1 / 2) ∧
    (polytopeSurfaceArea unitCubeAreas = 6 ∧
      ∫ g, polytopeShadow unitCubeAreas unitCubeNormals (unitDir g) ∂stdGaussianPi 3 = 3 / 2) := by
  sorry

end OMA.S_mo_328366
