import Mathlib

/-!
# OEIS A219558: Zhi-Wei Sun's conjecture on the thresholds s(m)

Source: https://oeis.org/A219558
Credit: Sudharsan Rajendiran

A219558(n) is the number of odd prime pairs `{p, q}` (`p > q`) with `p + (1 + (n mod 2)) q = n` and
`((p - 1 - (n mod 2))/q) = ((q + 1)/p) = 1` (Legendre symbols). For an integer `m`, the entry defines
`s(m)` as the smallest positive integer `s` such that for every `n ≥ s` there are primes `p > q > 2`
with `p + (1 + (n mod 2)) q = n` and `((p - (1 + (n mod 2)) m)/q) = ((q + m)/p) = 1`, and `s(m) = 0`
if no such `s` exists. Zhi-Wei Sun (Nov 2012) conjectured that `s(m)` is always positive, and in
particular that `s(0) = 1239`, `s(1) = 1470`, `s(-1) = 2192`, ..., `s(30) = 1820`, `s(-30) = 1284`
(61 listed values, `-30 ≤ m ≤ 30`). We state both parts as a conjunction.

Conventions: the Legendre symbols, all modulo odd primes, are `jacobiSym`; `s m` is the `sInf` of the
admissible thresholds, which is `0` exactly when there is none, matching the entry's convention.
-/

namespace OMA.S_oeis_a219558

/-- For `n`, there are primes `p > q > 2` with `p + (1 + (n mod 2)) q = n` and
`((p - (1 + (n mod 2)) m)/q) = ((q + m)/p) = 1`. -/
def Good (m : ℤ) (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < q ∧ q < p ∧ p + (1 + n % 2) * q = n ∧
    jacobiSym ((p : ℤ) - (1 + (n % 2 : ℕ)) * m) q = 1 ∧ jacobiSym ((q : ℤ) + m) p = 1

/-- `s(m)`: the least positive `s` with `Good m n` for all `n ≥ s`, or `0` if there is none. -/
noncomputable def s (m : ℤ) : ℕ := sInf {t : ℕ | 0 < t ∧ ∀ n ≥ t, Good m n}

/-- The conjectured values `(m, s(m))` listed in the entry. -/
def vals : List (ℤ × ℕ) :=
    [(0, 1239), (1, 1470), (-1, 2192), (2, 1034), (-2, 1292), (3, 1698), (-3, 1788), (4, 848),
      (-4, 1458), (5, 1490), (-5, 2558), (6, 1115), (-6, 1572), (7, 1550), (-7, 932), (8, 825),
      (-8, 2132), (9, 1154), (-9, 1968), (10, 1880), (-10, 1305), (11, 1052), (-11, 1230),
      (12, 2340), (-12, 1428), (13, 2492), (-13, 2673), (14, 1412), (-14, 1638), (15, 1185),
      (-15, 1230), (16, 978), (-16, 1605), (17, 1154), (-17, 1692), (18, 1757), (-18, 2292),
      (19, 1230), (-19, 2187), (20, 2048), (-20, 1372), (21, 1934), (-21, 1890), (22, 1440),
      (-22, 1034), (23, 1964), (-23, 1322), (24, 1428), (-24, 2042), (25, 1734), (-25, 1214),
      (26, 1260), (-26, 1230), (27, 1680), (-27, 1154), (28, 1652), (-28, 1808), (29, 1112),
      (-29, 1670), (30, 1820), (-30, 1284)]

theorem main : (∀ m : ℤ, 0 < s m) ∧ ∀ e ∈ vals, s e.1 = e.2 := by
  sorry

end OMA.S_oeis_a219558
