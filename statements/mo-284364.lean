import Mathlib

/-!
# Is there any closed form expression for $\sum_{k=2}^\infty(-1)^k \left(- \frac{1}{2}\right)^{\frac{k(k+1)}{2}}$?

Source: https://mathoverflow.net/questions/284364
Credit: @artnoage

The asker wants a closed form for the series
`S = sum_{k >= 2} (-1)^k (-1/2)^(k(k+1)/2)`, or at least a proof that it is an
irrational number. We state the second alternative: the real number `S` is irrational.
Modelling choices: the index `k >= 2` is shifted to `k = j + 2` with `j : ℕ`; the exponent
`k(k+1)/2` is a natural number division which is exact because `k(k+1)` is even; the sum is
Mathlib's `tsum` (the series converges absolutely, so this is the genuine sum).
-/

namespace OMA.S_mo_284364

theorem main : Irrational (∑' j : ℕ, (-1 : ℝ) ^ (j + 2) * (-1 / 2 : ℝ) ^ ((j + 2) * (j + 2 + 1) / 2)) := by
  sorry

end OMA.S_mo_284364
