import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Equidistribution of the orbit of `Λ ∈ SL(2, ℝ) / SL(2, ℤ)` under `diag(t^a, t^(-a))`

Source: https://mathoverflow.net/questions/453962

The space of lattices is the quotient of `SL(2, ℝ)` by right multiplication
by the image of `SL(2, ℤ)`, with its quotient topology and Borel σ-algebra. The measure parameter
is the given invariant probability measure on this space. For positive `t`,
`powerDiagonal a t` has diagonal entries `t ^ a` and `t ^ (-a)`. It takes
the identity value at zero, which has Lebesgue measure zero.

The statement gives the negative answer to the source's question for every
positive exponent. It uses the ordinary time integral from zero, normalized
by `T`, and tests against every real-valued compactly supported continuous
function on the lattice space.
-/

open Filter MeasureTheory Topology
open scoped MatrixGroups

namespace OMA.S_mo_453962

abbrev RealSL2 := SL(2, ℝ)

def integerSubgroup : Subgroup RealSL2 :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)).range

abbrev LatticeSpace := RealSL2 ⧸ integerSubgroup

instance : MeasurableSpace LatticeSpace := borel LatticeSpace

instance : BorelSpace LatticeSpace := ⟨rfl⟩

noncomputable def realDiagonal (r : ℝ) (hr : r ≠ 0) : RealSL2 :=
  ⟨Matrix.diagonal ![r, r⁻¹], by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simpa using mul_inv_cancel₀ hr⟩

noncomputable def powerDiagonal (a t : ℝ) : RealSL2 :=
  realDiagonal (Real.exp (Real.log t * a)) (Real.exp_pos _).ne'

theorem main :
    ∀ (μ : Measure LatticeSpace) [IsProbabilityMeasure μ]
      [SMulInvariantMeasure RealSL2 LatticeSpace μ] (a : ℝ), 0 < a →
      ¬ (∀ᵐ x ∂μ, ∀ f : C(LatticeSpace, ℝ), HasCompactSupport f →
        Tendsto (fun T : ℝ => (∫ t in 0..T, f (powerDiagonal a t • x)) / T)
          atTop (𝓝 (∫ y, f y ∂μ))) := by
  sorry

end OMA.S_mo_453962
