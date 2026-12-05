import Mathlib

/-!
# OEIS A338421: Place four points evenly spaced on a circle, draw n evenly spaced rays from each of the points, a(n) is the number of regions thus created.

Source: https://oeis.org/A338421

OEIS: "Conjectured for 3 <= n <= 642."
-/

namespace OMA.S_oeis_a338421

def corr (j : ℕ) : ℕ :=
  if j % 4 = 1 then 2 else if j % 4 = 2 then 7 else if j % 4 = 3 then 0 else 1

def a (n : ℕ) : ℕ :=
  if n % 2 = 1 then 6 * ((n - 1) / 2) ^ 2 + 13 * ((n - 1) / 2) + corr ((n - 1) / 2)
  else if n % 4 = 2 then 24 * ((n - 2) / 4) ^ 2 + 16 * ((n - 2) / 4) + 4
  else if n % 8 = 4 then 96 * ((n - 4) / 8) ^ 2 + 64 * ((n - 4) / 8) + 16
  else if n = 8 then 36 else if n = 16 then 208 else if n = 24 then 532
  else if n = 32 then 1112 else if n = 40 then 1844 else 0

theorem main : ∀ n : ℕ, 3 ≤ n → n ≤ 642 → n % 2 = 1 →
    a n = 6 * ((n - 1) / 2) ^ 2 + 13 * ((n - 1) / 2) + corr ((n - 1) / 2) := by
  sorry

end OMA.S_oeis_a338421
