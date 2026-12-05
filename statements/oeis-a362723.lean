import Mathlib

/-!
# OEIS A362723: supercongruences for the odd exponential of the Apéry numbers

Source: https://oeis.org/A362723
Credit: @sarveshkapre

For the Apéry numbers `b(k) = ∑ j ≤ k, C(k,j)^2 C(k+j,j)^2`, let
`E(x) = exp(∑_{k≥1} b(k) x^k/k)`. The sequence is
`a(n) = [x^n] (E(x)/E(-x))^n`. The logarithm of the quotient has
coefficient `2*b(k)/k` at positive odd degrees, including degree one,
and zero at even degrees. This gives the same initial terms and
includes the `k = 0` term of the entry’s Maple code.

The three conjectures below use the domains printed in the entry.
Each congruence says that the difference is an integer multiple
of the modulus.
-/

namespace OMA.S_oeis_a362723

open PowerSeries

def apery (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k+1), (k.choose j)^2 * ((k+j).choose j)^2

def oddLog : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k%2 = 1 then ((2*apery k : ℕ) : ℚ) / (k : ℚ) else 0

noncomputable def seq (n : ℕ) : ℚ :=
  coeff n (((exp ℚ).subst oddLog)^n)

theorem main :
    (∀ p : ℕ, p.Prime → 5 ≤ p →
      ∃ z : ℤ, seq p - seq 1 = (p : ℚ)^3 * (z : ℚ)) ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n : ℕ, 2 ≤ n →
      ∃ z : ℤ, seq (n*p) - seq n = (p : ℚ)^2 * (z : ℚ)) ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n : ℕ, 1 ≤ n → ∀ r : ℕ, 2 ≤ r →
      ∃ z : ℤ, seq (n*p^r) - seq (n*p^(r-1)) = (p : ℚ)^(2*r) * (z : ℚ)) := by
  sorry

end OMA.S_oeis_a362723
