import Mathlib

/-!
# OEIS A292364: Composites m such that each prime factor p > m of 2^m - 1 is primitive

Source: https://oeis.org/A292364
Credit: Sudharsan Rajendiran

A292364 lists the composites `m` such that each prime factor `p > m` of `2^m - 1` is a primitive
prime factor of `2^m - 1`. Charlie Neder (Jan 09 2019) considers the set `S` of numbers `n` such
that the greatest prime factor of `2^n - 1` is less than `n^2`; `S` begins
`{2, 3, 4, 6, 8, 9, 10, 11, 12, 14, 15, 18, 20, 21, 24, 28, 30, 36, 48, 60}` (from A005420), and he
conjectures that there are no further terms (which would make A292364 complete, with largest term
121). We state the conjecture that `S` is exactly this finite set.

Conventions: `n` ranges over integers `n >= 2` (for `n = 1`, `2^n - 1 = 1` has no prime factor).
The greatest prime factor of `2^n - 1` is less than `n^2` exactly when every prime dividing
`2^n - 1` is less than `n^2`. The listed set agrees with this definition for all `n < 400`
(checked numerically).
-/

namespace OMA.S_oeis_a292364

/-- `n` is in Neder's set `S`: `n >= 2` and every prime factor of `2^n - 1` is less than `n^2`. -/
def InS (n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ 2 ^ n - 1 → p < n ^ 2

theorem main :
    {n : ℕ | InS n} =
      ({2, 3, 4, 6, 8, 9, 10, 11, 12, 14, 15, 18, 20, 21, 24, 28, 30, 36, 48, 60} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a292364
