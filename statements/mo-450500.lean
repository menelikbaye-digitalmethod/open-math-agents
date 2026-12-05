import Mathlib

namespace OMA.S_mo_450500

open MeasureTheory
open scoped Matrix NNReal

variable {k : Type*} [Field k]

abbrev GL2 (k : Type*) [Field k] := Matrix.GeneralLinearGroup (Fin 2) k

def upperTriangular (t₁ t₂ : kˣ) (x : k) : GL2 k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(t₁ : k), x; 0, (t₂ : k)] (by
    simp [Matrix.det_fin_two])

def w : GL2 k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; -1, 0] (by
    simp [Matrix.det_fin_two])

def intertwiningIntegrand (f : GL2 k → ℂ) (g : GL2 k) (x : k) : ℂ :=
  f (w * upperTriangular 1 1 x * g)

variable [TopologicalSpace k] [IsTopologicalDivisionRing k]
  [MeasurableSpace k] [BorelSpace k] [T2Space k] [LocallyCompactSpace k]

noncomputable def fieldAbs (μ : Measure k) [μ.IsAddHaarMeasure] (a : kˣ) : ℝ≥0 :=
  Measure.addHaarScalarFactor (μ.map (ContinuousAddEquiv.mulLeft a⁻¹)) μ

def inInduced (μ : Measure k) [μ.IsAddHaarMeasure] (s : ℂ) (f : GL2 k → ℂ) : Prop :=
  Continuous f ∧
    ∀ (g : GL2 k) (t₁ t₂ : kˣ) (x : k),
      f (upperTriangular t₁ t₂ x * g) =
        ((fieldAbs μ (t₁ / t₂) : ℝ) : ℂ) ^ ((s + 1) / 2) * f g

noncomputable def intertwiningAtOne (μ : Measure k) (f : GL2 k → ℂ) (g : GL2 k) : ℂ :=
  ∫ x, intertwiningIntegrand f g x ∂μ

def isMaximalCompact (K : Subgroup (GL2 k)) : Prop :=
  IsCompact (K : Set (GL2 k)) ∧
    ∀ L : Subgroup (GL2 k), IsCompact (L : Set (GL2 k)) → K ≤ L → L = K

/--
Source https://mathoverflow.net/questions/450500, asked by D_S.

For any local field, the integral defining M(1) maps I(1) into the
right K-invariant functions in I(-1).

The opening sentence identifies G with GL₂ of the local field and K with
a maximal compact subgroup. We use the matrix group with its usual topology
and quantify over maximal compact subgroups. A local field here is a
nondiscrete locally compact Hausdorff topological field.

The formula for I(s) uses the upper triangular subgroup. Its diagonal
entries are units and its upper right entry lies in the local field.
The text prints ℝ for these entries. We read them as ranging over k
because the final question asks for any local field. The absolute value in that formula
is normalized by additive Haar scaling, so |a| is the factor by which
multiplication by a scales additive volume. The exponent uses complex
powers. The dx in the displayed integral is any regular additive Haar
measure on the Borel sets, with no preferred scalar normalization.
The two matrices in the integral are w and the upper triangular matrix
with diagonal entries 1. Integrability at s = 1 expresses that this
integral is defined. The final paragraph specifies the right action
through the equality M(1)f(g h) = M(1)f(g).

Numerical controls used Lebesgue measure and sample functions whose values
are the normalized absolute determinant divided by the squared bottom-row
Euclidean norm over ℝ, or by its fourth power over ℂ, times an angular
factor invariant under rescaling that row. In each field a quadrature
compared M(1)f at the identity, at the matrix with rows (2, 1) and (-1, 1),
and at its right translates by two elements of O(2) or U(2), respectively.
All values agreed with π to within 5 · 10⁻⁸.

Not stated here: convergence for other s, meromorphic continuation and
the global pole, which are background for the local question at s = 1.
-/
theorem main : ∀ (hnd : ¬ DiscreteTopology k)
    (μ : Measure k) [μ.IsAddHaarMeasure] (hμ : μ.Regular)
    (K : Subgroup (GL2 k)) (hK : isMaximalCompact K)
    (f : GL2 k → ℂ) (hf : inInduced μ 1 f),
    (∀ g : GL2 k, Integrable (intertwiningIntegrand f g) μ) ∧
      inInduced μ (-1) (intertwiningAtOne μ f) ∧
      ∀ (g : GL2 k) (h : K), intertwiningAtOne μ f (g * h) = intertwiningAtOne μ f g := by
  sorry

end OMA.S_mo_450500
