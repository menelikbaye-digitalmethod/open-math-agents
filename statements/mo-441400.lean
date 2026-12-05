import Mathlib

/-!
# Wiener sausages of anisotropically scaled Brownian motion

Source: https://mathoverflow.net/questions/441400/wiener-sausage-of-a-brownian-motion-with-coordinates-scaled-differently
Credit: @romechenko
-/

namespace OMA.S_mo_441400

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Pointwise Topology

abbrev Plane := ℝ × ℝ

def openDisk (R : ℝ) : Set Plane :=
  {z | z.1 ^ 2 + z.2 ^ 2 < R ^ 2}

def horizontalSegment (R : ℝ) : Set Plane :=
  Set.Icc (-R) R ×ˢ ({0} : Set ℝ)

def verticalSegment (R : ℝ) : Set Plane :=
  ({0} : Set ℝ) ×ˢ Set.Icc (-R) R

def scaledPath {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ) (ω : Ω) (a b : ℝ) : Set Plane :=
  (fun t : ℝ≥0 => (a * X t ω, b * Y t ω)) '' Set.Icc 0 1

noncomputable def expectedArea {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : ℝ≥0 → Ω → ℝ) (a b : ℝ) (K : Set Plane) : ℝ :=
  ∫ ω, (volume (scaledPath X Y ω a b + K)).toReal ∂P

noncomputable def expectedSausage {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : ℝ≥0 → Ω → ℝ) (R γ₁ γ₂ u : ℝ) : ℝ :=
  expectedArea P X Y (u ^ γ₁) (u ^ γ₂) (openDisk R)

/--
For two positive exponents the leading expected area is
π u^(γ₁+γ₂) / (min(γ₁, γ₂) log u). With only one positive exponent, the leading
constant is the mean area swept by a segment along the unscaled axis.
-/
theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Y : ℝ≥0 → Ω → ℝ),
    IsBrownianReal X P → IsBrownianReal Y P →
    IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P →
    ∀ R : ℝ, 0 < R →
    (∀ γ₁ γ₂ : ℝ, 0 < γ₁ → 0 < γ₂ →
      Tendsto (fun u : ℝ => expectedSausage P X Y R γ₁ γ₂ u *
        (min γ₁ γ₂ * Real.log u) / (Real.pi * u ^ (γ₁ + γ₂))) atTop (𝓝 1)) ∧
    (0 < expectedArea P X Y 1 1 (horizontalSegment R) ∧
      ∀ γ : ℝ, 0 < γ →
        Tendsto (fun u : ℝ => expectedSausage P X Y R 0 γ u / u ^ γ) atTop
          (𝓝 (expectedArea P X Y 1 1 (horizontalSegment R)))) ∧
    (0 < expectedArea P X Y 1 1 (verticalSegment R) ∧
      ∀ γ : ℝ, 0 < γ →
        Tendsto (fun u : ℝ => expectedSausage P X Y R γ 0 u / u ^ γ) atTop
          (𝓝 (expectedArea P X Y 1 1 (verticalSegment R)))) ∧
    (∀ u : ℝ, 0 < u →
      expectedSausage P X Y R 0 0 u = expectedArea P X Y 1 1 (openDisk R)) := by
  sorry

end OMA.S_mo_441400
