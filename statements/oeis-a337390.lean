import Mathlib

/-!
# A337390: Bala's conjecture a(n) = [x^n] ((1 + x^2)*(1 + x)^2/(1 - x)^2)^n

Source: https://oeis.org/A337390
Credit: @kristianstoyl

NAME: Expansion of sqrt((1-2*x+sqrt(1-12*x+4*x^2)) / (2 * (1-12*x+4*x^2))). Offset 0.
Data: 1, 4, 34, 328, 3334, 34904, 372436, 4027216, 43976774, 483860632, 5355697084, ...
(Column k = 2 of the array A337389.)

The conjecture stated here, from the FORMULA section of the entry (Peter Bala, May 02 2022):

  "Conjecture: a(n) = [x^n] ( (1 + x^2)*(1 + x)^2/(1 - x)^2 )^n. Equivalently,
  a(n) = Sum_{k = 0..n} Sum_{j = 0..n-2*k} binomial(n,k)*binomial(2*n,j)*
  binomial(3*n-2*k-j-1,n-2*k-j)."

Both displayed forms are stated, as a conjunction, for every n >= 0.

Formalization notes.
* a(n) is defined by the explicit formula of the entry (its first FORMULA line, also the
  Mathematica and PARI programs): a(n) = Sum_{k=0..n} 2^(n-k) * binomial(2*k,k) * binomial(2*n,2*k).
  The algebraic generating function of the NAME is not formalized. This is the same choice as in
  the statement of the sister entry A337389 (of which this is column k = 2).
* The coefficient extraction is done in `PowerSeries ℚ`, where `(1 - x)^2` is inverted with `⁻¹`.
* In the double sum the inner range j = 0..n-2*k is empty when 2*k > n; it is written
  `Finset.range (n + 1 - 2 * k)`, which is empty exactly in that case. For n >= 1 and
  2*k + j <= n the top entry 3*n-2*k-j-1 is nonnegative; for n = 0 the only term is
  binomial(-1, 0) = 1, which is also what the truncated natural subtraction gives (binomial(0,0)).
* The remarks that follow the conjecture in the entry (Gauss congruences if the conjecture holds,
  a numerical observation about supercongruences, and an observed formula for a(n)^2) are separate
  claims and are not stated here.

Data check: `a` reproduces the 11 DATA terms listed above, and the double sum agrees with `a` for
n = 0 .. 12.
-/

namespace OMA.S_oeis_a337390

open PowerSeries

/-- A337390(n) = Sum_{k=0..n} 2^(n-k) * binomial(2k,k) * binomial(2n,2k). -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), 2 ^ (n - k) * (2 * k).choose k * (2 * n).choose (2 * k)

/-- `(1 + x^2) * (1 + x)^2 / (1 - x)^2`. -/
noncomputable def F : PowerSeries ℚ := (1 + X ^ 2) * (1 + X) ^ 2 * ((1 - X) ^ 2)⁻¹

/-- Bala's conjecture, in both forms given in the entry. -/
theorem main : ∀ n : ℕ,
    (a n : ℚ) = coeff n (F ^ n) ∧
    a n = ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - 2 * k),
      n.choose k * (2 * n).choose j * (3 * n - 2 * k - j - 1).choose (n - 2 * k - j) := by
  sorry

end OMA.S_oeis_a337390
