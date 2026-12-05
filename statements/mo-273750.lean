import Mathlib

/-! MathOverflow question 273750: https://mathoverflow.net/questions/273750 -/

namespace OMA.S_mo_273750

open PowerSeries
open scoped PowerSeries.WithPiTopology

universe u

/-- The two variables mark total size and number of parts, respectively.
Each factor is the geometric series for the multiplicity of a single part size. -/
noncomputable def productSeries {R : Type u} [CommSemiring R] (f : ℕ → R) :
    PowerSeries (Polynomial R) := by
  letI : TopologicalSpace (Polynomial R) := ⊥
  exact ∏' i : ℕ, (1 + ∑' j : ℕ,
    PowerSeries.C (Polynomial.monomial (j+1) (f (i+1) ^ (j+1))) * X ^ ((i+1)*(j+1)))

/-- Extracting the coefficient for size n and length k gives the desired
unordered sum. The reciprocal-part case takes f(j) = 1/j over the rationals. -/
theorem main : ∀ {R : Type u} [CommSemiring R] (f : ℕ → R) (n k : ℕ),
    ∑ p : Nat.Partition n, (if p.parts.card = k then (p.parts.map f).prod else 0) =
      ((productSeries f).coeff n).coeff k := by sorry

end OMA.S_mo_273750
