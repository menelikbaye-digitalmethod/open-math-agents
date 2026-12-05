import Mathlib

/-!
# Determinants of positive noncommutative polynomials on unitary groups

Source: https://mathoverflow.net/questions/414937
Credit: @matteson

A fixed nonzero polynomial has positive real coefficients on its support.
Words use a generator or its inverse; the empty word is the constant term.
The source asks for high probability as dimension tends to infinity. We use
that standard reading, namely convergence of the normalized Haar probability
to one, for the explicitly proposed bound 1 / 2^(n^2).
-/

open MeasureTheory Filter
open scoped Topology

namespace OMA.S_mo_414937

abbrev Word (k : ℕ) := FreeMonoid (Fin k × Bool)
abbrev Polynomial (k : ℕ) := MonoidAlgebra ℝ (Word k)
abbrev UnitaryTuple (k n : ℕ) := Fin k → Matrix.unitaryGroup (Fin n) ℂ

noncomputable instance (k n : ℕ) : MeasurableSpace (UnitaryTuple k n) := borel _

noncomputable def wordEval {k n : ℕ} (w : Word k)
    (A : UnitaryTuple k n) : Matrix (Fin n) (Fin n) ℂ :=
  (FreeMonoid.lift (fun t : Fin k × Bool =>
    if t.2 then (A t.1)⁻¹ else A t.1) w).val

noncomputable def polyEval {k n : ℕ} (c : Polynomial k)
    (A : UnitaryTuple k n) : Matrix (Fin n) (Fin n) ℂ :=
  c.coeff.sum fun w r => (r : ℂ) • wordEval w A

/-- The polynomial is fixed independently of the matrix dimension. The measures
are normalized Haar measures on the product unitary groups. -/
theorem main :
    ∀ (k : ℕ) (c : Polynomial k), c ≠ 0 →
      (∀ w ∈ c.coeff.support, 0 < c.coeff w) →
      ∀ (μ : (n : ℕ) → Measure (UnitaryTuple k n)),
        (∀ n, IsProbabilityMeasure (μ n)) →
        (∀ n, Measure.IsMulLeftInvariant (μ n)) →
        Tendsto (fun n => μ n {A | ((2 : ℝ) ^ (n ^ 2))⁻¹ ≤
          ‖(polyEval c A).det‖}) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_414937
