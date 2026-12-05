import Mathlib

/-!
# A124642: Antidiagonal sums of A096465.

Source: https://oeis.org/A124642
Credit: @timlantin

The formula section of the entry has the line

  Conjecture: G.f.: -(1/2)*z*(2*z+(1-4*z^2)^(1/2)+1)/(1-4*z^2)^(1/2)/(z^2-1).
  - Maksym Voznyy (voznyy(AT)mail.ru), Aug 11 2009

Definition. The name of A124642 is: Antidiagonal sums of A096465. The name of A096465 is:
Triangle (read by rows) formed by setting all entries in the first column and in the main
diagonal ((i,i) entries) to 1 and the rest of the entries by the recursion
T(n, k) = T(n-1, k) + T(n, k-1). `T` below is this triangle (rows 1; 1, 1; 1, 2, 1; 1, 3, 4, 1;
1, 4, 8, 9, 1; ...), extended by 0 above the main diagonal, and
a(n) = Sum_{m=0..n} T(n-m, m), as in the Mathematica program of the entry
(`Sum[a[n-m, m], {m, 0, n}]` with `a[n_, m_] /; n<0 || m>n = 0`).
Data (offset 0): 1, 1, 2, 3, 5, 9, 15, 29, 50, 99, 176, 351, 638, 1275, ...

Offset. The present offset of A124642 is 0 (`%O 0,3`), but the entry records
`Offset changed by Reinhard Zumkeller, Jul 12 2012`, after the conjecture was written (2009),
and the stated expression was not adjusted: it has the factor z and expands as
z + z^2 + 2*z^3 + 3*z^4 + 5*z^5 + 9*z^6 + 15*z^7 + ..., so it is the generating function of the
sequence with its original offset 1. In terms of the present offset 0 the claim is therefore
[z^(n+1)] G = a(n) for all n >= 0 (and [z^0] G = 0); this is the reading that agrees with the
data (checked for n < 60) and it is the one stated here.

Formalization of the g.f. S is the formal power series over ℚ with S^2 = 1 - 4*z^2 and constant
term 1, that is S = (1-4*z^2)^(1/2) (the constant term selects the branch of the square root).
The stated expression equals z*(2*z + S + 1)/(2*S*(1 - z^2)), and G is determined by
G*(2*S*(1 - z^2)) = z*(2*z + S + 1) (the factor 2*S*(1 - z^2) has constant term 2).
-/

namespace OMA.S_oeis_a124642

open PowerSeries

/-- A096465: `T n 0 = 1`, `T n n = 1`, `T n k = T (n-1) k + T n (k-1)` for `0 < k < n`,
and `T n k = 0` for `k > n`. -/
def T : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => if k = n then 1 else if k < n then T n (k + 1) + T (n + 1) k else 0

/-- A124642 (offset 0): the antidiagonal sums of `T`. -/
def a (n : ℕ) : ℕ := ∑ m ∈ Finset.range (n + 1), T (n - m) m

/-- Voznyy's conjectured generating function: the coefficient of z^(n+1) in
z*(2*z + S + 1)/(2*S*(1 - z^2)), S = (1-4*z^2)^(1/2), is a(n). -/
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X ^ 2 →
    coeff 0 S = 1 →
    G * (2 * S * (1 - X ^ 2)) = X * (2 * X + S + 1) →
    coeff 0 G = 0 ∧ ∀ n : ℕ, coeff (n + 1) G = (a n : ℚ) := by
  sorry

end OMA.S_oeis_a124642
