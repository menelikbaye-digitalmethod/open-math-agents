import Mathlib

/-!
# A292824: the constant Product_{k>=1} (1 - exp(-Pi*(2k-1))) as a series in A081362

Source: https://oeis.org/A292824
Credit: @ivillar

Status: open conjecture (Simon Plouffe, Sep 09 2025), as listed in the entry.

A292824: decimal expansion of Product_{k>=1} (1 - exp(-Pi*(2*k-1))) = 0.95670872511358700344...
(the entry also gives the closed form 2^(1/8) * exp(-Pi/24)).

A081362 (offset 0): expansion of q^(1/24) * eta(q) / eta(q^2) in powers of q, that is, the
coefficients of Product_{m>=1} 1/(1 + x^m); data 1, -1, 0, -1, 1, -1, 1, -1, 2, -2, 2, ...

Conjecture (Simon Plouffe, Sep 09 2025): the constant equals Sum_{k>=0} A081362(k) / exp(k*Pi).

Formalization: `A081362 k` is the coefficient of x^k in Product_{m=1..k} 1/(1 + x^m), with
1/(1 + x^m) = Sum_j (-1)^j x^(m*j); the factors with m > k do not change this coefficient. The
constant is the real infinite product Product_{k>=0} (1 - exp(-Pi*(2*k+1))) (the index shifted by
one). `main` states that the real series Sum_{k>=0} A081362(k)/exp(k*Pi) equals this product.
-/

namespace OMA.S_oeis_a292824

/-- A081362(k): the coefficient of x^k in Product_{m >= 1} 1/(1 + x^m). -/
noncomputable def A081362 (k : ℕ) : ℤ :=
  PowerSeries.coeff k
    (∏ m ∈ Finset.Icc 1 k,
      PowerSeries.mk (fun j => if m ∣ j then (-1 : ℤ) ^ (j / m) else 0))

/-- Plouffe's conjecture: Sum_{k>=0} A081362(k)/exp(k*Pi) = Product_{k>=1} (1 - exp(-Pi*(2k-1))). -/
theorem main :
    ∑' k : ℕ, (A081362 k : ℝ) / Real.exp ((k : ℝ) * Real.pi) =
      ∏' k : ℕ, (1 - Real.exp (-(Real.pi * (2 * (k : ℝ) + 1)))) := by
  sorry

end OMA.S_oeis_a292824
