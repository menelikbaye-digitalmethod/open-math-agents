import Mathlib

/-!
# Showing positive stability of a matrix constructed from a positive matrix

Source: https://mathoverflow.net/questions/239178
Credit: @JeremyDevs

Question (MathOverflow 239178, 2016). `A` is a positive nonsingular matrix. Let `s > ρ(A)`. We
want to show that `B ≡ (AᵀA)⁻¹ (sI - Aᵀ)` is a positive stable matrix, i.e. all eigenvalues of
this matrix have a positive real part.

`main` states the claim.

Conventions:
* `A` is a real `n × n` matrix with all entries `> 0` and `det A ≠ 0`.
* `s > ρ(A)` is stated as: every complex eigenvalue `μ` of `A` (element of the spectrum of `A`
  viewed as a complex matrix) has `‖μ‖ < s`; the conclusion is about the complex eigenvalues
  of `B`.
-/

namespace OMA.S_mo_239178

/-- For an entrywise positive nonsingular real matrix `A` and `s > ρ(A)`, all eigenvalues of
`(AᵀA)⁻¹ (sI - Aᵀ)` have positive real part. -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ),
    (∀ i j, 0 < A i j) → A.det ≠ 0 →
    (∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖μ‖ < s) →
    ∀ μ ∈ spectrum ℂ (((A.transpose * A)⁻¹ *
      (s • (1 : Matrix (Fin n) (Fin n) ℝ) - A.transpose)).map (algebraMap ℝ ℂ)), 0 < μ.re := by
  sorry

end OMA.S_mo_239178
