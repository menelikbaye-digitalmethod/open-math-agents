import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Coefficients of the modular j-invariant modulo a prime

Source: https://mathoverflow.net/questions/257886
Credit: @neoKMS0

The source asks whether the count of coefficients nonzero modulo `p` tends to
infinity for every prime. It gives the linear lower bound as a conjecture at
`p = 2`. Voloch explains in the discussion that his transcendence result
implies the divergence claim.

The power series definitions follow @Dugongue's `statements/oeis-a000521.lean`.
-/

namespace OMA.S_mo_257886

open Filter PowerSeries
open scoped BigOperators

/-- The coefficientwise product `D = ∏_{k ≥ 1} (1 - q^k)^24`. -/
noncomputable def normalizedDiscriminant : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    coeff n (∏ k ∈ Finset.range n, (1 - X ^ (k + 1) : PowerSeries ℤ) ^ 24)

/-- The Eisenstein series `E₄ = 1 + 240 ∑_{n ≥ 1} σ₃(n) q^n`. -/
noncomputable def eisenstein4 : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℤ)

/-- The series `q j(q) = E₄³ / D`, where `D` has constant coefficient `1`. -/
noncomputable def shiftedJ : PowerSeries ℤ :=
  eisenstein4 ^ 3 * invOfUnit normalizedDiscriminant 1

/-- The coefficient at index `i` in `q j(q)` is at exponent `i - 1` in `j(q)`. -/
noncomputable def coefficientCount (p : ℕ) (x : ℝ) : ℕ :=
  {i : ℕ | (i : ℝ) - 1 ≤ x ∧ ¬ (p : ℤ) ∣ coeff i shiftedJ}.ncard

theorem main :
    (∀ p : ℕ, p.Prime → Tendsto (coefficientCount p) atTop atTop) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, c * x ≤ (coefficientCount 2 x : ℝ)) := by
  sorry

end OMA.S_mo_257886
