import Mathlib

/-!
# Eigenvalues of random matrices are measurable functions

Source: https://mathoverflow.net/questions/448391

Given any `n : ℕ`, there exists a Borel-measurable selection `eig` mapping each complex `n × n`
matrix `A` to an `n`-tuple of its eigenvalues such that the characteristic polynomial of `A`
factors as `∏ i, (X - C (eig A i))`.
-/

namespace OMA.S_mo_448391

/-- Complex `n × n` matrices admit a Borel-measurable selection of all `n` eigenvalues with
multiplicities. -/
theorem main :
    ∀ n : ℕ,
      let _ : MeasurableSpace (Matrix (Fin n) (Fin n) ℂ) := borel (Matrix (Fin n) (Fin n) ℂ)
      ∃ eig : Matrix (Fin n) (Fin n) ℂ → Fin n → ℂ,
        Measurable eig ∧
        ∀ A : Matrix (Fin n) (Fin n) ℂ,
          A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (eig A i)) := by
  sorry

end OMA.S_mo_448391
