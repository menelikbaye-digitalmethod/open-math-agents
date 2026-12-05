import Mathlib

/-!
# A059777: Number of self-conjugate three-quadrant Ferrers graphs that partition n.

Source: https://oeis.org/A059777
Credit: @jsnider3

Sergei N. Gladkovskii, Nov 25 2013:
G.f.: conjecture: 1/(Q(0) - 1), where Q(k) = 1 + (-x)^k - (-x)^(k+2)/Q(k+1); (continued fraction).

Conventions:
* The offset is 0. The sequence is defined through the first generating function in
  the entry, 1/((1+x)*Sum_{k>=0} (-x)^(k*(k+1)/2)). By Gauss's identity
  Sum_{k>=0} q^(k*(k+1)/2) = Product_{m>=1} (1-q^(2m))/(1-q^(2m-1)) at q = -x, this is
  the product of the factors (1+x^(2j+3))/(1-x^(2j+2)) for j ≥ 0. Thus a(n) counts the
  partitions of n in which even parts may repeat, each odd part at least 3 may occur
  once, and there is no part of size 1 (`ways`).
* Work with formal power series over ℚ. q k depth evaluates depth levels
  starting at k with terminal tail 1. For coefficient n, depth n+1 suffices:
  the first omitted tail Q(n+1) agrees with 1 through degree n. Inverting
  units and applying the preceding recurrence preserve agreement through degree n.
-/

namespace OMA.S_oeis_a059777

/-- Count choices from the product factors for part sizes at most the bound. -/
def ways : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n =>
    if k + 1 = 1 then ways k n
    else if (k + 1) % 2 = 0 then
      ∑ m ∈ Finset.range (n / (k + 1) + 1), ways k (n - m * (k + 1))
    else ways k n + (if k + 1 ≤ n then ways k (n - (k + 1)) else 0)

def a (n : ℕ) : ℕ := ways n n

noncomputable def q (k : ℕ) : ℕ → PowerSeries ℚ
  | 0 => 1
  | d + 1 =>
    let x : PowerSeries ℚ := -PowerSeries.X
    1 + x ^ k - x ^ (k + 2) * (q (k + 1) d)⁻¹

theorem main : ∀ n : ℕ, (a n : ℚ) =
    PowerSeries.coeff n ((q 0 (n + 1) - 1)⁻¹) := by
  sorry

end OMA.S_oeis_a059777
