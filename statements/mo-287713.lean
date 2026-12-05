import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Squarefreeness of polynomials over `k[x]` vs `k[[x]]`

Source: https://mathoverflow.net/questions/287713

In a UFD, an element is squarefree if it has no repeated irreducible factor (equivalently,
`∀ d, d * d ∣ f → IsUnit d`). A polynomial `f ∈ k[x, y] = k[x][y]` can acquire more factors
when mapped into `k[[x]][y]`, where `k[[x]]` is the ring of formal power series in `x`.
The source asks whether a squarefree polynomial in `k[x, y]` can fail to be squarefree in
`k[[x]][y]`.

The answer is negative over every field `k` of arbitrary characteristic: every squarefree
polynomial in `k[x][y]` remains squarefree in `k[[x]][y]`.

Conventions:
* `k[x, y]` is represented as `Polynomial (Polynomial k)`, and `k[[x]][y]` as
  `Polynomial (PowerSeries k)`, with the canonical embedding induced on coefficients by
  `Polynomial.coeToPowerSeries.ringHom : Polynomial k →+* PowerSeries k`.
* `Squarefree` is Mathlib's standard predicate `∀ x, x * x ∣ r → IsUnit x`, which coincides
  with having no repeated irreducible factor in any UFD (such as `k[x][y]` and `k[[x]][y]`).
-/

namespace OMA.S_mo_287713

/-- For every field `k`, a squarefree polynomial in `k[x][y]` remains squarefree in `k[[x]][y]`. -/
theorem main :
    ∀ (k : Type) [Field k] (f : Polynomial (Polynomial k)),
      Squarefree f → Squarefree (f.map Polynomial.coeToPowerSeries.ringHom) := by
  sorry

end OMA.S_mo_287713
