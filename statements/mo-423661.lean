import Mathlib

/-!
# Eisenstein series evaluated at $2i$

Source: https://mathoverflow.net/questions/423661
Credit: @pankajarm

What is stated: for every complex s with real part greater than 1, the sum the asker ends with,
the sum over all integer pairs (c, d) other than (0, 0) of (4 c^2 + d^2)^(-s), equals
(1 - 2^(-s) + 2^(1 - 2 s)) / 2 times the sum over all integer pairs (c, d) other than (0, 0) of
(c^2 + d^2)^(-s). The second sum is the Epstein sum belonging to the point i, the one the asker
already identifies with the Dedekind zeta function of Q(i) (it is 4 zeta_{Q(i)}(s), the 4 counting
the units), so this is a closed formula for the asked sum: it is
2 (1 - 2^(-s) + 2^(1 - 2 s)) zeta_{Q(i)}(s), equivalently
E(2i, s) = (2^s - 1 + 2^(1 - s)) / 2 * E(i, s).
Reading choices: s is complex with Re s > 1, the region where both double series converge
absolutely; the sums are unordered sums (tsum) over the pairs in Z x Z with the term of the pair
(0, 0) set to 0; powers are complex powers of positive integers cast to the complex numbers.
Asks left out: the asker's guess that a ray class zeta function appears is not addressed as such
(the formula shows the sum is an elementary factor times the Dedekind zeta function of Q(i));
the identification of the second sum with 4 zeta_{Q(i)}(s), which the asker states as known, is
not restated in Lean.
How it is settled: proved in the proof file, by splitting Z x Z along its three sublattices of
index 2 (first coordinate even, second coordinate even, coordinate sum even), whose indicator
functions add up to 1 plus twice the indicator of 2 Z x 2 Z.
-/

namespace OMA.S_mo_423661

theorem main : ∀ s : ℂ, 1 < s.re →
    ∑' p : ℤ × ℤ, (if p = 0 then (0 : ℂ) else ((4 * p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℂ) ^ (-s)) =
      (1 - (2 : ℂ) ^ (-s) + (2 : ℂ) ^ (1 - 2 * s)) / 2 *
        ∑' p : ℤ × ℤ, (if p = 0 then (0 : ℂ) else ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℂ) ^ (-s)) := by sorry

end OMA.S_mo_423661
