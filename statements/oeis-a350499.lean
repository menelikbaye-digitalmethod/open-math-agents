import Mathlib

/-!
# A350499: Unsigned coefficients of free moment partition polynomials determining the free cumulants from the free moments of free probability theory.

Source: https://oeis.org/A350499 (OEIS Foundation, CC BY-SA 4.0)
Credit: @marcusbuffett

Entry A350499, offset 1 (irregular triangle with row lengths A000041).
Data: 1, 1, 1, 1, 3, 2, 1, 4, 2, 10, 5, 1, 5, 5, 15, 15, 35, 14, ...
Formula section:
  O.g.f.: C(x) = 1 + c_1 x + c_2 x^2 + ... = x / M^(-1)(x), the shifted reciprocal of the
  compositional inverse of a power series M(x) = x + m_1 x^2 + m_2 x^3 + ..., the o.g.f. of
  the free moments m_n in free probability theory.
  Conjecture: free cumulants in terms of the free moments are R(n,1) for n > 0 where
  R(n,k) = R(n-1,k+1) - Sum_{j=1..n-1} R(j,k)*R(n-j,1) for n > 1, k > 0 with
  R(1,k) = m_k for k > 0. - Mikhail Kurkov, Mar 30 2025
Example section: c_2 = m_2 - m_1^2, c_3 = m_3 - 3 m_2 m_1 + 2 m_1^3.

Formalization notes:
* The free moments m_1, m_2, ... are the indeterminates MvPolynomial.X 1, MvPolynomial.X 2,
  ... over the integers (MvPolynomial.X 0 does not occur in the conjecture).
* R n k is Kurkov's array for n >= 1; the value R 0 k = 0 is never used. In the case
  n + 2 the sum runs over j = i + 1 with i = 0, ..., n, so R(n-j,1) becomes R (n + 1 - i) 1.
* M is the series 1 + m_1 x + m_2 x^2 + ..., so x * M is the series M(x) of the entry.
  C(x) = x / M^(-1)(x) says M^(-1)(y) = y / C(y); putting y = x * M(x) this is
  C(x * M(x)) = M(x), which is the hypothesis below (it determines C). The free cumulant
  c_n is the coefficient of x^n in C.
-/

namespace OMA.S_oeis_a350499

/-- Kurkov's array R(n,k). -/
noncomputable def R : ℕ → ℕ → MvPolynomial ℕ ℤ
  | 0, _ => 0
  | 1, k => MvPolynomial.X k
  | n + 2, k => R (n + 1) (k + 1) - ∑ i : Fin (n + 1), R (i + 1) k * R (n + 1 - i) 1
termination_by n => n
decreasing_by all_goals omega

/-- The series 1 + m_1 x + m_2 x^2 + ... of the free moments. -/
noncomputable def M : PowerSeries (MvPolynomial ℕ ℤ) :=
  PowerSeries.mk fun n => if n = 0 then 1 else MvPolynomial.X n

theorem main :
    ∀ C : PowerSeries (MvPolynomial ℕ ℤ), C.subst (PowerSeries.X * M) = M →
      ∀ n : ℕ, 1 ≤ n → R n 1 = PowerSeries.coeff n C := by
  sorry

end OMA.S_oeis_a350499
