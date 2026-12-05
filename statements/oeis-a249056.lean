import Mathlib

/-!
# A249056: a(n) = Product_{i=1..floor(n/2)} (2n-i)*(2n+i)

Source: https://oeis.org/A249056
Credit: @trnorga

The entry lists as a `Conjecture` (R. J. Mathar, Jul 27 2022, %F section) that the sequence
is D-finite and satisfies the three-term polynomial recurrence

  36*n*(3n-1)*(3n-2)*(879441252621897n^2 - 3487718196355549n + 3398030540730836)*a(n)
  - 12*(n-1)*(17789803949566350n^4 - 310811840802783855n^3 + 977412572410742017n^2
        - 1228202974684130738n + 638585163822021576)*a(n-1)
  - 15*(n-2)*(549650782888685625n^6 - 2729474655610903750n^5 + 4816600358041763875n^4
        - 3395195710682405750n^3 + 230889009555801948n^2 + 1176562067066757228n
        - 715918902620114592)*a(n-2)
  + 5*(5n-11)*(n-3)*(5n-14)*(5n-13)*(5n-12)*(1976644883285150n^2 - 4064135701440945n
        + 2004921500186538)*a(n-3) = 0

for all n >= 3, with a(n) as in the %N line and a(0) = a(1) = 1 from the empty product.
The statement below is that identity, read with the `a(n-1)`, `a(n-2)`, `a(n-3)` factors exactly
as printed (the shifted factors `5n-11`, `5n-14`, `5n-13`, `5n-12` in the last term are kept
verbatim rather than re-indexed).

Remarks: the recurrence has been checked numerically against the product definition for
3 <= n <= 59 (all 57 cases vanish), and the product definition matches every term of the
b-file b249056.txt (n = 0..17).
-/

namespace OMA.S_oeis_a249056

/-- A249056: the product of (2n-i)*(2n+i) over i = 1..floor(n/2); the empty product is 1,
so a 0 = 1 and a 1 = 1. -/
def a (n : ℕ) : ℕ := ∏ i ∈ Finset.Icc 1 (n / 2), (2 * n - i) * (2 * n + i)

/-- Left-hand side of the conjectured D-finite recurrence, in integers. -/
def recurrenceLHS (n : ℕ) : ℤ :=
  36 * (n : ℤ) * (3 * (n : ℤ) - 1) * (3 * (n : ℤ) - 2) *
      (879441252621897 * (n : ℤ) ^ 2 - 3487718196355549 * (n : ℤ) + 3398030540730836) *
      (a n : ℤ)
  - 12 * ((n : ℤ) - 1) *
      (17789803949566350 * (n : ℤ) ^ 4 - 310811840802783855 * (n : ℤ) ^ 3
        + 977412572410742017 * (n : ℤ) ^ 2 - 1228202974684130738 * (n : ℤ)
        + 638585163822021576) * (a (n - 1) : ℤ)
  - 15 * ((n : ℤ) - 2) *
      (549650782888685625 * (n : ℤ) ^ 6 - 2729474655610903750 * (n : ℤ) ^ 5
        + 4816600358041763875 * (n : ℤ) ^ 4 - 3395195710682405750 * (n : ℤ) ^ 3
        + 230889009555801948 * (n : ℤ) ^ 2 + 1176562067066757228 * (n : ℤ)
        - 715918902620114592) * (a (n - 2) : ℤ)
  + 5 * (5 * (n : ℤ) - 11) * ((n : ℤ) - 3) * (5 * (n : ℤ) - 14) * (5 * (n : ℤ) - 13) *
      (5 * (n : ℤ) - 12) *
      (1976644883285150 * (n : ℤ) ^ 2 - 4064135701440945 * (n : ℤ) + 2004921500186538) *
      (a (n - 3) : ℤ)

theorem main : ∀ n : ℕ, 3 ≤ n → recurrenceLHS n = 0 := by
  sorry

end OMA.S_oeis_a249056
