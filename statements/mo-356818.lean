import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Nonconvergence of primitive-root p-adic logarithmic averages

The source asks if these averages of a unit power series always converge.
The statement gives a negative answer at every prime, including for units
with constant coefficient one and all remaining coefficients divisible by p².

The logarithm in the formula uses its series on the open unit ball around
one. The supplied units take values there at every shifted p-power root of
unity. We index positive levels as `n + 1`, so the normalization is `p ^ n`.

Source: https://mathoverflow.net/questions/356818
Formalization: Maurizio Parton with Codex.
-/

open Filter Finset
open scoped BigOperators Topology

namespace OMA.S_mo_356818

variable (p : ℕ) [Fact p.Prime]

/-- Evaluation of an integral p-adic power series at a point of the open unit disk. -/
noncomputable def evaluate (f : PowerSeries ℤ_[p]) (x : ℂ_[p]) : ℂ_[p] :=
  ∑' k : ℕ, algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] (f.coeff k)) * x ^ k

/-- The local p-adic logarithm `log_p (1 + x)`. -/
noncomputable def logOneAdd (x : ℂ_[p]) : ℂ_[p] :=
  ∑' k : ℕ, (-1 : ℂ_[p]) ^ k * x ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[p])

/-- The average from the source at level `n + 1`. -/
noncomputable def primitiveAverage (f : PowerSeries ℤ_[p]) (n : ℕ) : ℂ_[p] :=
  (∑ ζ ∈ primitiveRoots (p ^ (n + 1)) ℂ_[p], logOneAdd p (evaluate p f (ζ - 1) - 1)) /
    ((p : ℂ_[p]) ^ n)

theorem main : ∀ (p : ℕ) [Fact p.Prime], ∃ f : PowerSeries ℤ_[p],
    f.constantCoeff = 1 ∧
    (∀ k : ℕ, (p : ℤ_[p]) ^ 2 ∣ f.coeff (k + 1)) ∧
    IsUnit f ∧
    ¬ ∃ L : ℂ_[p], Tendsto (primitiveAverage p f) atTop (𝓝 L) := by
  sorry

end OMA.S_mo_356818
