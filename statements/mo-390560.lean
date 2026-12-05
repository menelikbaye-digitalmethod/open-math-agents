import Mathlib
/-! # Sobolev spaces and spectral theorem
https://mathoverflow.net/questions/390560

In the given pure point resolution of the oscillator, the scalar spectral measure
of a vector has mass equal to its squared coefficient at each eigenvalue (adding
masses for multiplicities). The spectral calculus domain test for the power is
square integrability of the power function against this measure.
-/
namespace OMA.S_mo_390560
open MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable def scalarSpectral {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) (l : ℕ → ℝ) (v : H) : Measure ℝ :=
  Measure.sum (fun i => ENNReal.ofReal (‖e.repr v i‖ ^ 2) • Measure.dirac (l i ^ 2))
theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℂ H) (l : ℕ → ℝ), (∀ i, 0 < l i) → Monotone l →
    Filter.Tendsto l Filter.atTop Filter.atTop → ∀ (a : ℝ) (v : H),
    MemLp (fun t : ℝ => t ^ (a / 2)) 2 (scalarSpectral e l v) ↔
    Summable (fun i => l i ^ (2 * a) * ‖e.repr v i‖ ^ 2) := by sorry
end OMA.S_mo_390560
