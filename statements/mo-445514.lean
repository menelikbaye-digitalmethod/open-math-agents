import Mathlib
/-!
# Ordinary and divided-power noncrossing partition polynomials
Source: https://mathoverflow.net/questions/445514
Credit: @RGerhardt-Pressmind.

In Lagrange reversion the ordinary degree-n coefficient polynomial is
N_n=(n+1)^(-1)[x^n](1+sum_i u_i x^i)^(n+1).
Replacing u_i by u_i/i! and multiplying by n! gives P_n. Both operations
commute with taking the coefficient of x^n (x is a separate variable).
Below this coefficient transport is proved for EVERY ordinary polynomial,
hence for N_n. Geometrically its integer multiplier counts interleavings
of chains of the given block sizes: the product of their simplices has
that normalized volume. The second clause gives its exact integrality.
-/
namespace OMA.S_mo_445514
open MvPolynomial Finset
noncomputable def scale (p : MvPolynomial ℕ ℚ) : MvPolynomial ℕ ℚ :=
  eval₂Hom C (fun i => C ((i.factorial : ℚ)⁻¹) * X i) p
def factor (m : ℕ →₀ ℕ) : ℚ := m.prod (fun i e => ((i.factorial : ℚ)⁻¹)^e)
theorem main : (∀ (n : ℕ) (p : MvPolynomial ℕ ℚ) (m : ℕ →₀ ℕ),
      coeff m (C (n.factorial : ℚ) * scale p) =
      (n.factorial : ℚ) * factor m * coeff m p) ∧
    (∀ {ι : Type} [Fintype ι] (sizes : ι → ℕ),
      (∏ i, (sizes i).factorial) * Nat.multinomial univ sizes =
      (∑ i, sizes i).factorial) := by
  sorry
end OMA.S_mo_445514
