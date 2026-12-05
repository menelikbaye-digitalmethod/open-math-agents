import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# How localized can a polynomial be in the L1 norm?

Source: https://mathoverflow.net/questions/319193

For every degree bound $n$ and every $0<s<2$, the ratio of the integral of the absolute
value over a Lebesgue-measurable subset of $[-1,1]$ of measure $s$ to the corresponding
integral over its complement in $[-1,1]$ has a sharp upper bound. A measurable set and
a nonzero real polynomial of degree at most $n$ attain the bound. The zero polynomial is
excluded because its ratio is undefined. The ratio is at most
$\frac{2s}{2-s}(1+\frac{8(n+1)}{2-s})^n$.
-/

namespace OMA.S_mo_319193

open MeasureTheory Set
open scoped Polynomial

/-- The interval on which the polynomial is measured. -/
def domain : Set ℝ := Icc (-1) 1

/-- The measurable subsets of the domain with the prescribed Lebesgue measure. -/
def admissible (s : ℝ) (E : Set ℝ) : Prop :=
  E ⊆ domain ∧ NullMeasurableSet E volume ∧ volume E = ENNReal.ofReal s

/-- The integral of the absolute value of the polynomial over the given set. -/
noncomputable def mass (p : ℝ[X]) (E : Set ℝ) : ℝ :=
  ∫ x in E, |p.eval x|

/-- The localization ratio on an admissible set. -/
noncomputable def ratio (p : ℝ[X]) (E : Set ℝ) : ℝ :=
  mass p E / mass p (domain \ E)

/-- A uniform upper bound for the localization ratio exists and is attained. -/
theorem main :
    ∀ (n : ℕ) (s : ℝ), 0 < s → s < 2 →
      ∃ B : ℝ,
        B ≤ (2 * s / (2 - s)) * (1 + 8 * (n + 1) / (2 - s)) ^ n ∧
        (∀ (E : Set ℝ) (p : ℝ[X]), admissible s E → p ≠ 0 → p.natDegree ≤ n →
          0 < mass p (domain \ E) ∧ ratio p E ≤ B) ∧
        ∃ (E : Set ℝ) (p : ℝ[X]), admissible s E ∧ p ≠ 0 ∧ p.natDegree ≤ n ∧
          ratio p E = B := by
  sorry

end OMA.S_mo_319193
