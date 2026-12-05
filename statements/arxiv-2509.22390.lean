import Mathlib

/-!
# The congruence behind the sharpness example for self-dual supercuspidals of GL(2N)

Source: https://arxiv.org/abs/2509.22390, the auxiliary congruence in the proof of Theorem 3.12
(Moshe Adrian and Shaun Stevens, "On sharpness in Local Converse Theorems for classical groups
and G_2")

In the proof of Theorem 3.12 the authors put M = 2 * floor(N / 2) and define an odd integer m by
m = N + 1 if N is even and m = (3N + (-1)^((N+1)/2)) / 2 if N is odd. They then use, as an
exercise in congruences left to the reader, that the least integer r with r * m congruent to
1 or to -1 modulo 2N is r = M - 1 (so r = N - 1 for even N and r = N - 2 for odd N). This is the
statement formalized here, for both parities of N.

This is only the elementary arithmetic step of that proof. It is not Theorem 3.12 itself (which is
about representations of GL(2N) over a p-adic field), and it is not the open question of the
paper, Conjecture 3.10, which is not stated here.

Modelling notes: r ranges over positive integers (the least such r is meant; without positivity
there is no least one). We assume N ≥ 2, since for N = 1 the value M - 1 = -1 is not positive.
For odd N the numerator 3N + (-1)^((N+1)/2) is even, so the integer division by 2 is exact.
-/

namespace OMA.S_arxiv_2509_22390

/-- The integer `m` chosen in the proof of Theorem 3.12: `N + 1` for even `N`, and
`(3N + (-1)^((N+1)/2)) / 2` for odd `N`. -/
def m (N : ℕ) : ℤ :=
  if Even N then (N : ℤ) + 1 else (3 * (N : ℤ) + (-1) ^ ((N + 1) / 2)) / 2

/-- For `N ≥ 2`, the least positive integer `r` with `r * m ≡ ±1 (mod 2N)` is
`M - 1`, where `M = 2 * ⌊N / 2⌋`. -/
theorem main : ∀ N : ℕ, 2 ≤ N →
    IsLeast {r : ℤ | 0 < r ∧ (r * m N ≡ 1 [ZMOD 2 * (N : ℤ)] ∨ r * m N ≡ -1 [ZMOD 2 * (N : ℤ)])}
      (2 * ((N / 2 : ℕ) : ℤ) - 1) := by
  sorry

end OMA.S_arxiv_2509_22390
