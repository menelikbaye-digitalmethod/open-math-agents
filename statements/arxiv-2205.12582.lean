import Mathlib

open Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

/-!
# Hyperbolic Michael–Simon inequality for mean curvature

Cui and Zhao, *Locally constrained flows and Michael–Simon type
inequalities in hyperbolic space*, arXiv:2205.12582v5, Conjecture 1.8
(equation (1.5)). This is also the k = 1 inequality in Conjecture 1.9.

Use upper half-space coordinates, whose metric is y⁻² times the
Euclidean metric. The positive smooth function is specified by an
ambient extension so its normal derivative in (1.5) is defined. The
normalized Euclidean Hausdorff measures with densities y⁻ⁿ and y⁻⁽ⁿ⁻¹⁾
give the area and boundary area of the induced metric.
-/

namespace OMA.S_arxiv_2205_12582

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

def height {n : ℕ} (x : Ambient n) : ℝ := x (Fin.last n)

/-- An oriented compact hypersurface in the upper half-space model.
Locally the smooth defining function has nonzero differential.
The second defining function cuts out the boundary transversely. -/
structure Surface (n : ℕ) where
  neighborhood : Set (Ambient n)
  open_neighborhood : IsOpen neighborhood
  positive_height : ∀ x ∈ neighborhood, 0 < height (n := n) x
  level : Ambient n → ℝ
  cut : Ambient n → ℝ
  smooth_level : ContDiffOn ℝ ⊤ level neighborhood
  smooth_cut : ContDiffOn ℝ ⊤ cut neighborhood
  regular_level : ∀ x ∈ neighborhood, level x = 0 → gradient level x ≠ 0
  regular_boundary : ∀ x ∈ neighborhood, level x = 0 → cut x = 0 →
    ∀ a b : ℝ, a • gradient level x + b • gradient cut x = 0 → a = 0 ∧ b = 0
  compact_surface : IsCompact {x ∈ neighborhood | level x = 0 ∧ 0 ≤ cut x}

def carrier {n : ℕ} (M : Surface n) : Set (Ambient n) :=
  {x ∈ M.neighborhood | M.level x = 0 ∧ 0 ≤ M.cut x}

def boundary {n : ℕ} (M : Surface n) : Set (Ambient n) :=
  {x ∈ M.neighborhood | M.level x = 0 ∧ M.cut x = 0}

def density {n : ℕ} (k : ℕ) (x : Ambient n) : ℝ≥0∞ :=
  ENNReal.ofReal ((height (n := n) x)⁻¹ ^ k)

def area {n : ℕ} (M : Surface n) : Measure (Ambient n) :=
  (μHE[n].withDensity (density n)).restrict (carrier M)

def boundaryArea {n : ℕ} (M : Surface n) : Measure (Ambient n) :=
  (μHE[n - 1].withDensity (density (n - 1))).restrict (boundary M)

def normal {n : ℕ} (M : Surface n) (x : Ambient n) : Ambient n :=
  ‖gradient M.level x‖⁻¹ • gradient M.level x

def basis {n : ℕ} (i : Fin (n + 1)) : Ambient n :=
  EuclideanSpace.single i 1

/-- Normalized mean curvature for the metric `y⁻² ds²`. The normalized
Euclidean divergence of the unit normal gives the Euclidean term. -/
def mean {n : ℕ} (M : Surface n) (x : Ambient n) : ℝ :=
  height (n := n) x *
      ((∑ i, (fderiv ℝ (normal M) x (basis (n := n) i)) i) / n) -
    height (n := n) (normal M x)

/-- The radial potential is the hyperbolic cosine of the distance
from the point at unit height above the Euclidean origin. -/
def radial {n : ℕ} (x : Ambient n) : ℝ :=
  (‖x‖ ^ 2 + 1) / (2 * height (n := n) x)

def tangentGradSize {n : ℕ} (M : Surface n) (f : Ambient n → ℝ) (x : Ambient n) : ℝ :=
  height (n := n) x * ‖gradient f x - ⟪gradient f x, normal M x⟫ • normal M x‖

/-- The derivative of `f * radial` in the hyperbolic unit normal `yN`,
where `N` is the Euclidean unit normal. -/
def normalDerivative {n : ℕ} (M : Surface n) (f : Ambient n → ℝ)
    (x : Ambient n) : ℝ :=
  height (n := n) x * radial (n := n) x * fderiv ℝ f x (normal M x) +
    f x * (⟪x, normal M x⟫ - radial (n := n) x * height (n := n) (normal M x))

def lhs {n : ℕ} (M : Surface n) (f : Ambient n → ℝ) : ℝ :=
  (∫ x, radial (n := n) x * Real.sqrt ((f x)^2 * (mean M x)^2 + (tangentGradSize M f x)^2) -
    normalDerivative M f x ∂area M) + ∫ x, f x ∂boundaryArea M

def Conjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ C > (0 : ℝ), ∀ (M : Surface n) (f : Ambient n → ℝ),
    ContDiffOn ℝ ⊤ f M.neighborhood → (∀ x ∈ carrier M, 0 < f x) →
    C * (∫ x, (f x) ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂area M) ^
      (((n : ℝ) - 1) / (n : ℝ)) ≤ lhs M f

theorem main : Conjecture := by
  sorry

end OMA.S_arxiv_2205_12582
