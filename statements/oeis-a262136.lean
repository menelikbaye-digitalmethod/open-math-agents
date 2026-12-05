import Mathlib

/-!
# OEIS A262136: distinct fractional parts of alternating harmonic segments

Source: https://oeis.org/A262136
Credit: Sudharsan Rajendiran

A262136(n) (offset 1) is the number of distinct fractional parts of the numbers
`Sum_{i=j..k} (-1)^i/i` with `1 ≤ j ≤ k ≤ n` (1, 2, 4, 7, 11, 14, 20, ...). Zhi-Wei Sun conjectured
(Sep 2015):
(i) Suppose that `Sum_{i=j..k} (-1)^i/i` and `Sum_{r=s..t} (-1)^r/r` with `0 < min{2,k} ≤ j ≤ k`,
`0 < min{2,t} ≤ s ≤ t` and `j ≤ s` have the same fractional part, but the ordered pairs `(j,k)` and
`(s,t)` are different. Then the two sums are equal. Moreover, if `j` is odd, then `j > 1`,
`k = j(j+1)` and `(s,t) = (j+2, j(j+1)-1)`; if `j` is even, then either (`k = j+1` and
`s = t = j(j+1)`), or (`k = j(j+1)-1` and `(s,t) = (j+2, j(j+1))`).
(ii) Let `a > b ≥ 0` and `m > 0` be integers with `gcd(a,b) = 1 < max{a,m}`. For each `r = 0, 1`,
the numbers `Sum_{i=j..k} (-1)^(i-rj)/(ai-b)^m` with `1 ≤ j ≤ k` (and `j > 1` if `k > a-b = 1`)
have pairwise distinct fractional parts.
Part (i) implies that `a(n) = n(n-1)/2 + 2 - floor((sqrt(4n+1)-1)/2) - floor((sqrt(4n+1)-1)/4)` for
all `n > 1`. We state (i), (ii) and this formula, as a conjunction.

Conventions: sums are in `ℚ`, fractional parts are `Int.fract`; in (ii) the parameters `a, b` are
called `u, v`, and `ai - b` is a natural subtraction, exact since `u > v` and `i ≥ 1`; the
exponent `i - rj` is natural since `i ≥ j`. Pairwise distinct is over different pairs `(j,k)`.
The formula is stated with real square roots and integer floors.
-/

namespace OMA.S_oeis_a262136

/-- `Sum_{i=j..k} (-1)^i / i`. -/
def S (j k : ℕ) : ℚ := ∑ i ∈ Finset.Icc j k, (-1 : ℚ) ^ i / i

/-- A262136(n): the number of distinct fractional parts of `S j k`, `1 ≤ j ≤ k ≤ n`. -/
def a (n : ℕ) : ℕ :=
  (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p => p.1 ≤ p.2).image
    fun p => Int.fract (S p.1 p.2)).card

/-- The admissible pairs of (i): `0 < min{2,k} ≤ j ≤ k`. -/
def Adm (j k : ℕ) : Prop := 0 < min 2 k ∧ min 2 k ≤ j ∧ j ≤ k

/-- The sums of (ii): `Sum_{i=j..k} (-1)^(i-rj) / (ui - v)^m`. -/
def T (u v m r j k : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc j k, (-1 : ℚ) ^ (i - r * j) / ((u * i - v : ℕ) : ℚ) ^ m

/-- The admissible pairs of (ii): `1 ≤ j ≤ k`, and `j > 1` if `k > u - v = 1`. -/
def Adm2 (u v j k : ℕ) : Prop := 1 ≤ j ∧ j ≤ k ∧ (1 < k → u - v = 1 → 1 < j)

theorem main :
    (∀ j k s t : ℕ, Adm j k → Adm s t → j ≤ s → (j, k) ≠ (s, t) →
      Int.fract (S j k) = Int.fract (S s t) →
        S j k = S s t ∧
        (Odd j → 1 < j ∧ k = j * (j + 1) ∧ s = j + 2 ∧ t = j * (j + 1) - 1) ∧
        (Even j → (k = j + 1 ∧ s = j * (j + 1) ∧ t = j * (j + 1)) ∨
          (k = j * (j + 1) - 1 ∧ s = j + 2 ∧ t = j * (j + 1)))) ∧
    (∀ u v m : ℕ, v < u → 0 < m → Nat.gcd u v = 1 → 1 < max u m → ∀ r : ℕ, r ≤ 1 →
      ∀ j k s t : ℕ, Adm2 u v j k → Adm2 u v s t → (j, k) ≠ (s, t) →
        Int.fract (T u v m r j k) ≠ Int.fract (T u v m r s t)) ∧
    (∀ n : ℕ, 1 < n →
      (a n : ℤ) = n * (n - 1) / 2 + 2 - ⌊(Real.sqrt (4 * n + 1) - 1) / 2⌋ -
        ⌊(Real.sqrt (4 * n + 1) - 1) / 4⌋) := by
  sorry

end OMA.S_oeis_a262136
