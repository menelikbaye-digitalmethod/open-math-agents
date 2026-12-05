import Mathlib

/-!
# OEIS A039831: largest coefficient of Product (1+q+q^3+...+q^(2i-1))

Source: https://oeis.org/A039831 (OEIS Foundation, CC BY-SA 4.0).

Entry: Largest coefficient in expansion of Product (1+q^1+q^3...+q^(2i-1)),
i=1 to n (offset 1; data 1, 2, 4, 13, 57, 315, ...).

Conjecture (Vaclav Kotesovec, Jan 05 2023): a(n) ~ 3 * n^n / exp(n).

Formalization notes:
* The i-th factor is 1 + q + q^3 + ... + q^(2i-1), i.e. 1 plus the odd powers
  q^(2k+1) for k < i; this reproduces the data (a(2) = 2 from
  (1+q)(1+q+q^3) = 1+2q+q^2+q^3+q^4).
* The largest coefficient of a polynomial P is the maximum of its
  coefficients of degree 0, ..., deg P.
* `~` is `Asymptotics.IsEquivalent` as n → ∞.
-/

namespace OMA.S_oeis_a039831

open Polynomial Filter Asymptotics

/-- The factor 1 + q + q^3 + ... + q^(2i-1). -/
noncomputable def factor (i : ℕ) : ℕ[X] := 1 + ∑ k ∈ Finset.range i, X ^ (2 * k + 1)

/-- The product of the factors for i = 1, ..., n. -/
noncomputable def prod (n : ℕ) : ℕ[X] := ∏ i ∈ Finset.Icc 1 n, factor i

/-- A039831(n): the largest coefficient of `prod n`. -/
noncomputable def a (n : ℕ) : ℕ := (Finset.range ((prod n).natDegree + 1)).sup (prod n).coeff

/-- Kotesovec's conjecture: a(n) ~ 3 * n^n / e^n. -/
theorem main :
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => 3 * (n : ℝ) ^ n / Real.exp n) := by
  sorry

end OMA.S_oeis_a039831
