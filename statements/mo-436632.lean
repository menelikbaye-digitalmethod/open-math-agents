import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Nat.Factorial.Cast

/-!
# Separation of positive zeros of Bessel functions of distinct integer orders

Source: https://mathoverflow.net/questions/436632
Credit: @koganei

The positive zeros of each integer-order Bessel function are indexed by the
positive integers. Quantifying over the zeros themselves gives the same pairs
as the two independent indices in the question (DLMF §10.21(i)).
-/

namespace OMA.S_mo_436632

/-- Bessel's function of the first kind at nonnegative integer order,
using the power series in https://dlmf.nist.gov/10.2.E2. -/
noncomputable def besselJ (n : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * (x / 2) ^ (n + 2 * k) /
    ((k.factorial : ℝ) * ((n + k).factorial : ℝ))

theorem main : ∃ c α : ℝ, 0 < c ∧ 0 < α ∧
    ∀ (μ ν : ℕ), μ ≠ ν → ∀ (x y : ℝ), 0 < x → 0 < y →
      besselJ μ x = 0 → besselJ ν y = 0 → c * x ^ (-α) ≤ |x - y| := by
  sorry

end OMA.S_mo_436632
