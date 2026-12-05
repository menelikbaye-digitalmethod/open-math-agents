import Mathlib
/-! # Link between Schur polynomials and generators of the Virasoro algebra
https://mathoverflow.net/questions/500533 -/
namespace OMA.S_mo_500533
open MvPolynomial
abbrev P := MvPolynomial ℕ ℚ
/-- Complete functions in bosonic times (variable i denotes x_(i+1)), by Newton's recurrence. -/
noncomputable def h : ℕ → P
| 0 => 1
| k+1 => C ((k+1 : ℚ)⁻¹) * ∑ i : Fin (k+1), C (i.val+1 : ℚ) * X i.val * h (k-i.val)
termination_by k => k
/-- Jacobi-Trudi matrix, with negative subscripts interpreted as zero. -/
noncomputable def entry {r : ℕ} (l : Fin r → ℕ) : Matrix (Fin r) (Fin r) P := fun i j =>
 if i.val ≤ l i + j.val then h (l i + j.val - i.val) else 0
noncomputable def schur {r : ℕ} (l : Fin r → ℕ) : P := Matrix.det (entry l)
/-- Monomial expansion of n²/4 + ∑ j x_j ∂_j: on x^a each x_j ∂_j contributes a_j. -/
noncomputable def L (n : ℤ) (p : P) : P := ∑ a ∈ p.support, monomial a (((n:ℚ)^2/4 + (Finsupp.weight (fun i : ℕ => i+1) a : ℕ)) * coeff a p)
theorem main : ∀ (r : ℕ) (l : Fin r → ℕ), Antitone l → ∀ n : ℤ,
 L n (schur l) = C ((n:ℚ)^2/4 + (∑ i, l i : ℕ)) * schur l := by sorry
end OMA.S_mo_500533
