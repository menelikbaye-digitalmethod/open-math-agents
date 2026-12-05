import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# When does convergence of Schatten norms imply convergence in Schatten norm?

Source: https://mathoverflow.net/questions/348514

The exponent ranges over all positive real numbers. The spaces are separable Hilbert spaces
with real or complex scalars. We use the approximation-number characterization of the singular
values of a compact operator, counting from zero. The Schatten class is defined by summability
of the powers of these values. The first implication asks whether strong operator convergence
and convergence of the Schatten quasi-norms give convergence in the Schatten quasi-norm.

The question also asks about hypotheses on singular values. The second assertion characterizes
when the complete singular-value data alone force convergence under the same quasi-norm
hypothesis. They do so exactly when the target operator is zero.
-/

open Filter Topology

namespace OMA.S_mo_348514

variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-- Approximants of rank at most `k`. The finite-dimensionality condition is explicit. -/
def RankAtMost (A : H →L[𝕜] K) (k : ℕ) : Prop :=
  FiniteDimensional 𝕜 A.range ∧ Module.finrank 𝕜 A.range ≤ k

/-- The singular value with zero-based index `k`, expressed as an approximation number. -/
noncomputable def singular (A : H →L[𝕜] K) (k : ℕ) : ℝ :=
  sInf {r | ∃ B : H →L[𝕜] K, RankAtMost B k ∧ ‖A - B‖ = r}

/-- Membership in the Schatten class of exponent `p`. -/
def InSchatten (p : ℝ) (A : H →L[𝕜] K) : Prop :=
  IsCompactOperator A ∧ Summable (fun k ↦ singular A k ^ p)

/-- The Schatten norm, or quasi-norm for `p < 1`. -/
noncomputable def schattenNorm (p : ℝ) (A : H →L[𝕜] K) : ℝ :=
  (∑' k, singular A k ^ p) ^ (1 / p)

theorem main :
    ∀ [CompleteSpace H] [CompleteSpace K]
      [TopologicalSpace.SeparableSpace H] [TopologicalSpace.SeparableSpace K],
    ∀ (p : ℝ), 0 < p → ∀ (A : ℕ → H →L[𝕜] K) (Z : H →L[𝕜] K),
      (∀ n, InSchatten p (A n)) → InSchatten p Z →
      Tendsto (fun n ↦ schattenNorm p (A n)) atTop (𝓝 (schattenNorm p Z)) →
      ((∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (Z x))) →
        (∀ n, InSchatten p (A n - Z)) ∧
        Tendsto (fun n ↦ schattenNorm p (A n - Z)) atTop (𝓝 0)) ∧
      (Z = 0 ↔ ∀ B : ℕ → H →L[𝕜] K,
        (∀ n, InSchatten p (B n)) → (∀ n k, singular (B n) k = singular (A n) k) →
        Tendsto (fun n ↦ schattenNorm p (B n - Z)) atTop (𝓝 0)) := by sorry

end OMA.S_mo_348514
