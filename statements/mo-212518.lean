import Mathlib
/-! # Asymptotics of a Bivariate Generating Function
Source: https://mathoverflow.net/questions/212518

The polynomials P n are the x-coefficients of the displayed rational function:
multiplication by its denominator gives exactly the three recurrence equations
below. The unrestricted ratio asymptotic (both indices tending to infinity)
is impossible, independently of the proposed real-valued comparison function.
-/
namespace OMA.S_mo_212518
open Filter Polynomial
 theorem main :
    ∀ P : ℕ → Polynomial ℝ,
      P 0 = 1 → P 1 = 1 + X ^ 2 →
      (∀ n, P (n + 2) = (1 + X) * P (n + 1) + (X ^ 3 - X) * P n) →
      ¬ ∃ f : ℕ × ℕ → ℝ,
        Tendsto (fun p : ℕ × ℕ => (P p.1).coeff p.2 / f p)
          (atTop ×ˢ atTop) (nhds 1) := by sorry
end OMA.S_mo_212518
