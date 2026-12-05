import Mathlib

/-! # Smooth subvarieties through a singular point
Source: https://mathoverflow.net/questions/356301

Consider the complex hypersurface `x² + y³ + z⁵ = 0` in affine three-space
(a surface), and its Jacobian singular locus. We use the formal-local test
for a smooth embedded curve: at a smooth point its completed local ring is
`ℂ[[t]]`, and a closed immersion into affine three-space is surjective on
cotangent spaces. Thus the three restricted coordinates have zero constant
term, and at least one has nonzero linear coefficient. The statement rules
out even such a formal parametrization, not just algebraic smooth curves.
-/
namespace OMA.S_mo_356301

theorem main :
    (∀ x y z : ℂ, (x ^ 2 + y ^ 3 + z ^ 5 = 0 ∧
      (2 : ℂ) * x = 0 ∧ (3 : ℂ) * y ^ 2 = 0 ∧ (5 : ℂ) * z ^ 4 = 0) ↔
      (x = 0 ∧ y = 0 ∧ z = 0)) ∧
    (∀ x y z : PowerSeries ℂ,
      PowerSeries.coeff 0 x = 0 → PowerSeries.coeff 0 y = 0 →
      PowerSeries.coeff 0 z = 0 → x ^ 2 + y ^ 3 + z ^ 5 = 0 →
      PowerSeries.coeff 1 x = 0 ∧ PowerSeries.coeff 1 y = 0 ∧
        PowerSeries.coeff 1 z = 0) := by sorry

end OMA.S_mo_356301
