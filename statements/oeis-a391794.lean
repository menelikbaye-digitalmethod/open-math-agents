import Mathlib

/-!
# A391794: Coefficients in the expansion of A(q) = lim{M->inf} Sum{n=0..2M} (-1)^n / ((q^2;q)n * (q^2;q^2)n).

Source: https://oeis.org/A391794
Credit: @rantech-za

Definitions, following the entry:
* `U(k,q) = 1 / (Prod_{j=0..k-1} (1 - q^(j+2)) * Prod_{j=0..k-1} (1 - q^(2j+2)))`, a formal
  power series over the integers. Here `G m` is the geometric series
  `1/(1 - q^m) = Sum_i q^(m i)`, so `U k = Prod_{j<k} G (j+2) * G (2j+2)`.
* `A(q) = lim_{M -> oo} Sum_{n=0..2M} (-1)^n U(n,q)`: the limit of power series is taken
  coefficientwise (the q-adic topology), so `a n` is the eventual value of the coefficient of
  `q^n` in the even partial sum. It exists, since the partial sums for `2M` and `2M+2` differ
  by `U(2M+2) - U(2M+1)`, which has order at least `2M+3`. This is also how the PARI/Python
  program of the entry computes the terms.
* `b(n) = A002513(n)`, the coefficient of `x^n` in `Prod_{k>0} 1/((1 - x^k)(1 - x^(2k)))`.
  Factors with `k > n` do not change that coefficient, so the product is truncated to
  `k = 1..n`.

The entry records two conjectures (both fitted to `n <= 10000`), stated here as a conjunction:
1. `log(a(n)) = Pi*sqrt(n) - (7/4)*log(n) + C + O(n^(-1/2))` for some constant `C`
   (numerically `C ~ -2.34`; the value is not part of the claim);
2. `a(n) ~ (Pi/4)*b(n)/sqrt(n)`.
-/

namespace OMA.S_oeis_a391794

open Filter Asymptotics Real

theorem main :
    let G : ℕ → PowerSeries ℤ := fun m => PowerSeries.mk fun n => if m ∣ n then 1 else 0
    ∀ a b : ℕ → ℤ,
      (∀ n : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
        PowerSeries.coeff n (∑ k ∈ Finset.range (2 * M + 1),
          (-1 : PowerSeries ℤ) ^ k * ∏ j ∈ Finset.range k, (G (j + 2) * G (2 * j + 2))) = a n) →
      (∀ n : ℕ, b n = PowerSeries.coeff n (∏ k ∈ Finset.range n, (G (k + 1) * G (2 * k + 2)))) →
      (∃ C : ℝ, (fun n : ℕ => Real.log (a n) - (π * √(n : ℝ) - 7 / 4 * Real.log n + C))
          =O[atTop] fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      (fun n : ℕ => (a n : ℝ)) ~[atTop] fun n : ℕ => π / 4 * (b n : ℝ) / √(n : ℝ) := by
  sorry

end OMA.S_oeis_a391794
