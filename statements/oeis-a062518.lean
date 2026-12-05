import Mathlib

/-!
# OEIS A062518: largest exponent k such that n^k is not pandigital

Source: https://oeis.org/A062518
Credit: Sudharsan Rajendiran

A062518(n) is the (conjectural) largest exponent `k` such that `n^k` does not contain all of the
digits 0 through 9 in decimal, or 0 if no such `k` exists (for example if `n` is a power of 10). The
listed terms are conjectural (the entry notes it is not known how many have been proved). We state
the conjectured values for all listed `n ≤ 69` other than the powers of ten `1` and `10` (where the
value is 0): for each listed pair `(n, k)`, the decimal expansion of `n^k` misses some digit, and
`n^e` contains all ten digits for every `e > k`.

Conventions: the set of decimal digits of `x` is `(Nat.digits 10 x).toFinset`; containing all ten
digits means this set is `Finset.range 10`.
-/

namespace OMA.S_oeis_a062518

/-- `x` contains all ten decimal digits. -/
def Pandigital (x : ℕ) : Prop := (Nat.digits 10 x).toFinset = Finset.range 10

/-- The listed pairs `(n, A062518(n))` for `2 ≤ n ≤ 69`, `n ≠ 10`. -/
def data : List (ℕ × ℕ) :=
  [(2, 168), (3, 106), (4, 84), (5, 65), (6, 64), (7, 61), (8, 56), (9, 53), (11, 41), (12, 51),
  (13, 37), (14, 34), (15, 34), (16, 42), (17, 27), (18, 25), (19, 44), (20, 168), (21, 29),
  (22, 24), (23, 50), (24, 23), (25, 29), (26, 31), (27, 28), (28, 28), (29, 45), (30, 106),
  (31, 28), (32, 18), (33, 24), (34, 34), (35, 18), (36, 32), (37, 25), (38, 17), (39, 41),
  (40, 84), (41, 23), (42, 19), (43, 20), (44, 29), (45, 39), (46, 32), (47, 15), (48, 29),
  (49, 16), (50, 65), (51, 29), (52, 29), (53, 30), (54, 18), (55, 17), (56, 33), (57, 19),
  (58, 31), (59, 27), (60, 64), (61, 26), (62, 19), (63, 24), (64, 28), (65, 17), (66, 15),
  (67, 21), (68, 25), (69, 13)]

theorem main :
    ∀ q ∈ data, ¬ Pandigital (q.1 ^ q.2) ∧ ∀ e : ℕ, q.2 < e → Pandigital (q.1 ^ e) := by
  sorry

end OMA.S_oeis_a062518
