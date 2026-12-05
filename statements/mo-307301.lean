import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Does preserving closed and co-closed forms imply preserving all co-closed forms?

Source: https://mathoverflow.net/questions/307301
Credit: @priit2000

Both properties are local in the source and target. The statement quantifies
over every pair of open coordinate domains with arbitrary smooth metrics.
The parameter `q` is one less than the form degree, so `q + 1 < n` expresses
the original bounds. No rank condition is imposed on the map.
-/

namespace OMA.S_mo_307301

open scoped Topology ContDiff
open Set

abbrev Coord (n : ℕ) := Fin n → ℝ
abbrev Form (n k : ℕ) := Coord n → Coord n [⋀^Fin k]→L[ℝ] ℝ
abbrev MetricCoefficients (n : ℕ) := Coord n → Matrix (Fin n) (Fin n) ℝ

/-- Smooth positive definite covariant metric coefficients on a chart. -/
def IsChartMetric {n : ℕ} (g : MetricCoefficients n) (S : Set (Coord n)) : Prop :=
  (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) S) ∧ ∀ x ∈ S, (g x).PosDef

/-- Raise every covariant index and multiply by the Riemannian volume density. -/
noncomputable def raisedDensity {n k : ℕ} (g : MetricCoefficients n) (form : Form n k) :
    Form n k := fun x =>
  Real.sqrt (g x).det • (form x).compContinuousLinearMap ((g x)⁻¹).mulVecLin.toContinuousLinearMap

/-- The divergence of the raised density is zero. This is the coordinate
formula for vanishing Riemannian codifferential of a differential form. -/
def CoclosedOn {n q : ℕ} (g : MetricCoefficients n) (U : Set (Coord n))
    (form : Form n (q + 1)) : Prop :=
  ∀ x ∈ U, ∀ vs : Fin q → Coord n,
    ∑ i : Fin n, (fderiv ℝ (raisedDensity g form) x (Pi.single i 1)) (Fin.cons (Pi.single i 1) vs) = 0

noncomputable def pull {n k : ℕ} (f : Coord n → Coord n) (form : Form n k) : Form n k :=
  fun x => (form (f x)).compContinuousLinearMap (fderiv ℝ f x)

/-- For each open subset of the target chart, test all smooth forms there.
An arbitrary extension outside that open subset has no effect on the test. -/
def PreservesCoclosed {n : ℕ} (q : ℕ) (S T : Set (Coord n))
    (g h : MetricCoefficients n) (f : Coord n → Coord n)
    (extra : Set (Coord n) → Form n (q + 1) → Prop) : Prop :=
  ∀ U : Set (Coord n), IsOpen U → U ⊆ T → ∀ form : Form n (q + 1),
    ContDiffOn ℝ ∞ form U → extra U form → CoclosedOn h U form →
      CoclosedOn g (S ∩ f ⁻¹' U) (pull f form)

theorem main :
    ∀ (n q : ℕ), q + 1 < n → ∀ (S T : Set (Coord n)), IsOpen S → IsOpen T →
      ∀ (g h : MetricCoefficients n), IsChartMetric g S → IsChartMetric h T →
      ∀ f : Coord n → Coord n, ContDiffOn ℝ ∞ f S → MapsTo f S T →
        PreservesCoclosed q S T g h f (fun U form => ∀ x ∈ U, extDeriv form x = 0) →
        PreservesCoclosed q S T g h f (fun _ _ => True) := by
  sorry

end OMA.S_mo_307301
