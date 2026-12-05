import OMAStatements.S_oeis_a351338

-- Reduction oeis-a351338.R1 of oeis-a351338: all n outside three explicit families of residue classes, by polynomial identities
-- Credit: @darbybailey
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A351338 by polynomial identities, outside three families of residue classes

The statement asks, for every natural number `n`, for natural numbers `m x y z` with `z ≤ m` and
`n = x^3 + y^3 - (z^3 + m^3)`: two cubes added and two cubes subtracted.

This file proves the statement for every `n` except those in the following residue classes,
which are left as the three hypotheses:

* `H1`: `n ≡ 25` or `299 (mod 324)`;
* `H2`: `n ≡ 2` or `16 (mod 18)`;
* `H3`: `n ≡ 4` or `5 (mod 9)`.

For sums of four integer cubes with free signs, the classes of `H3` are the classical open case,
the classes of `H2` are the ones treated by Demjanenko, and the classes `7` and `11 (mod 18)`,
which contain those of `H1`, have a classical identity with three cubes of one sign. Here the
signs are fixed (two added, two subtracted), so that identity is not available.

Every identity used has the shape
`(a j + p)^3 + (b j + q)^3 - ((a j + r)^3 + (b j + s)^3) = M j + c`.

Residues `0, 3, 1, 10, 8, 17` modulo `6` or `18`:

* `6k        = (k+1)^3 + (k-1)^3 - (k^3 + k^3)`                       for `k ≥ 1`;
* `6k + 3    = k^3 + (2k-5)^3 - ((k-4)^3 + (2k-4)^3)`                 for `k ≥ 4`;
* `18k + 1   = (2k+14)^3 + (3k+30)^3 - ((2k+23)^3 + (3k+26)^3)`       for `k ≥ 0`;
* `18k + 10  = (k+6)^3 + (3k+33)^3 - ((k+15)^3 + (3k+32)^3)`          for `k ≥ 0`;
* `18k + 8   = (k-5)^3 + (3k-30)^3 - ((k-14)^3 + (3k-29)^3)`          for `k ≥ 14`;
* `18k + 17  = (2k-12)^3 + (3k-27)^3 - ((2k-21)^3 + (3k-23)^3)`       for `k ≥ 11`.

These six identities are classical: with free signs they are the identities for `6k`, `6k+3`,
`18k+1`, `18k+8` and the ones obtained from them by replacing `k` with `-k`, listed in the Wikipedia
article "Sum of four cubes problem" (attributed there to Sierpiński and Schinzel, 1959). Each of
them happens to have two cubes of each sign.

Residues `7` and `11` modulo `18`, split by the residue modulo `324` (each for `j ≥ 0`). These
identities were found for this file by a computer search over identities of the shape above; they
have not been compared with the literature:

* `54j + 7 = (j+198)^3 + (6j+1298)^3 - ((j+234)^3 + (6j+1297)^3)`
* `54j + 151 = (2j+7)^3 + (3j+20)^3 - ((2j+16)^3 + (3j+16)^3)`
* `108j + 1159 = (3j+17)^3 + (4j+7)^3 - ((3j+1)^3 + (4j+16)^3)`
* `162j + 43 = (2j+1600)^3 + (9j+7385)^3 - ((2j+1681)^3 + (9j+7381)^3)`
* `162j + 61 = (j+54)^3 + (6j+437)^3 - ((j+90)^3 + (6j+436)^3)`
* `324j + 241 = (4j+1590)^3 + (9j+3677)^3 - ((4j+1671)^3 + (9j+3661)^3)`
* `324j + 1753 = (3j+17)^3 + (4j+6)^3 - ((3j+1)^3 + (4j+15)^3)`
* `54j + 281 = (2j+9)^3 + (3j+4)^3 - ((2j)^3 + (3j+8)^3)`
* `54j + 12629 = (j+36)^3 + (6j+106)^3 - ((j)^3 + (6j+107)^3)`
* `108j + 461 = (3j+28)^3 + (4j+53)^3 - ((3j+44)^3 + (4j+44)^3)`
* `162j + 551 = (2j+10)^3 + (3j+4)^3 - ((2j+1)^3 + (3j+8)^3)`
* `324j + 2783 = (3j+25)^3 + (4j+50)^3 - ((3j+41)^3 + (4j+41)^3)`
* `324j + 135191 = (4j+82)^3 + (9j+85)^3 - ((4j+1)^3 + (9j+101)^3)`

The finitely many `n` below the range of these identities are settled by explicit witnesses.
-/

namespace OMA.R_oeis_a351338_R1

/-- The statement for `n ≡ 25` or `299 (mod 324)`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 324 = 25 ∨ n % 324 = 299 →
    ∃ m x y z : ℕ, z ≤ m ∧ (n : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3)

/-- The statement for `n ≡ 2` or `16 (mod 18)`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 18 = 2 ∨ n % 18 = 16 →
    ∃ m x y z : ℕ, z ≤ m ∧ (n : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3)

/-- The statement for `n ≡ 4` or `5 (mod 9)`. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 9 = 4 ∨ n % 9 = 5 →
    ∃ m x y z : ℕ, z ≤ m ∧ (n : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3)

theorem small_47_0 (k : ℕ) (hhi : k < 39) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 2 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨8, 6, 7, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 2, 10, 5, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 9, 2, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 10, 0, by norm_num, by norm_num⟩
  · exact ⟨0, 7, 10, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 12, 0, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 10, 1, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 11, 2, by norm_num, by norm_num⟩
  · exact ⟨9, 1, 15, 2, by norm_num, by norm_num⟩
  · exact ⟨14, 0, 18, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 15, 3, by norm_num, by norm_num⟩
  · exact ⟨5, 10, 14, 2, by norm_num, by norm_num⟩
  · exact ⟨12, 7, 18, 8, by norm_num, by norm_num⟩
  · exact ⟨26, 2, 28, 5, by norm_num, by norm_num⟩
  · exact ⟨8, 12, 15, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 10, 16, 4, by norm_num, by norm_num⟩
  · exact ⟨6, 13, 15, 5, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 18, 5, by norm_num, by norm_num⟩
  · exact ⟨15, 1, 21, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 14, 16, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 10, 19, 1, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 19, 0, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 19, 0, by norm_num, by norm_num⟩
  · exact ⟨12, 16, 19, 12, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 20, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 14, 19, 5, by norm_num, by norm_num⟩
  · exact ⟨9, 4, 21, 5, by norm_num, by norm_num⟩
  · exact ⟨12, 0, 22, 5, by norm_num, by norm_num⟩
  · exact ⟨15, 1, 24, 11, by norm_num, by norm_num⟩
  · exact ⟨10, 16, 19, 8, by norm_num, by norm_num⟩
  · exact ⟨9, 4, 22, 6, by norm_num, by norm_num⟩
  · exact ⟨21, 10, 27, 11, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 22, 4, by norm_num, by norm_num⟩
  · exact ⟨5, 12, 21, 5, by norm_num, by norm_num⟩
  · exact ⟨14, 15, 22, 6, by norm_num, by norm_num⟩
  · exact ⟨9, 13, 22, 9, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 23, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 23, 2, by norm_num, by norm_num⟩
  · exact ⟨17, 15, 25, 12, by norm_num, by norm_num⟩

theorem small_83_0 (k : ℕ) (hhi : k < 60) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 4 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨2, 3, 4, 0, by norm_num, by norm_num⟩
  · exact ⟨0, 4, 7, 0, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 9, 5, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 10, 1, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 11, 2, by norm_num, by norm_num⟩
  · exact ⟨12, 4, 15, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 13, 1, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 13, 4, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 14, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 13, 4, by norm_num, by norm_num⟩
  · exact ⟨5, 12, 12, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 15, 6, by norm_num, by norm_num⟩
  · exact ⟨5, 0, 16, 0, by norm_num, by norm_num⟩
  · exact ⟨18, 13, 21, 11, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 17, 5, by norm_num, by norm_num⟩
  · exact ⟨18, 7, 22, 6, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 17, 8, by norm_num, by norm_num⟩
  · exact ⟨9, 10, 18, 8, by norm_num, by norm_num⟩
  · exact ⟨5, 6, 18, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 13, 16, 3, by norm_num, by norm_num⟩
  · exact ⟨8, 6, 19, 0, by norm_num, by norm_num⟩
  · exact ⟨11, 7, 20, 5, by norm_num, by norm_num⟩
  · exact ⟨14, 16, 19, 10, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 20, 11, by norm_num, by norm_num⟩
  · exact ⟨0, 10, 19, 0, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 16, 1, by norm_num, by norm_num⟩
  · exact ⟨13, 4, 22, 2, by norm_num, by norm_num⟩
  · exact ⟨17, 16, 22, 10, by norm_num, by norm_num⟩
  · exact ⟨5, 3, 21, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 21, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 16, 18, 0, by norm_num, by norm_num⟩
  · exact ⟨9, 6, 22, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 3, 22, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 22, 0, by norm_num, by norm_num⟩
  · exact ⟨14, 3, 24, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 13, 21, 2, by norm_num, by norm_num⟩
  · exact ⟨16, 7, 25, 5, by norm_num, by norm_num⟩
  · exact ⟨20, 22, 23, 14, by norm_num, by norm_num⟩
  · exact ⟨11, 3, 24, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 13, 22, 1, by norm_num, by norm_num⟩
  · exact ⟨17, 1, 27, 12, by norm_num, by norm_num⟩
  · exact ⟨7, 19, 19, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 19, 0, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 22, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 19, 20, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 24, 3, by norm_num, by norm_num⟩
  · exact ⟨9, 6, 25, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 17, 22, 5, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 25, 3, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 25, 1, by norm_num, by norm_num⟩
  · exact ⟨20, 3, 30, 14, by norm_num, by norm_num⟩
  · exact ⟨20, 7, 29, 5, by norm_num, by norm_num⟩
  · exact ⟨8, 19, 22, 4, by norm_num, by norm_num⟩
  · exact ⟨14, 7, 27, 3, by norm_num, by norm_num⟩
  · exact ⟨6, 16, 24, 5, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 26, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 0, 27, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 21, 22, 3, by norm_num, by norm_num⟩
  · exact ⟨5, 15, 25, 0, by norm_num, by norm_num⟩
  · exact ⟨11, 17, 25, 2, by norm_num, by norm_num⟩

theorem small_83_1 (k : ℕ) (hlo : 60 ≤ k) (hhi : k < 120) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 4 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨5, 18, 24, 2, by norm_num, by norm_num⟩
  · exact ⟨23, 25, 29, 20, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 27, 0, by norm_num, by norm_num⟩
  · exact ⟨9, 1, 28, 9, by norm_num, by norm_num⟩
  · exact ⟨14, 16, 27, 6, by norm_num, by norm_num⟩
  · exact ⟨9, 13, 27, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 3, 28, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 22, 23, 8, by norm_num, by norm_num⟩
  · exact ⟨14, 21, 25, 3, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 28, 1, by norm_num, by norm_num⟩
  · exact ⟨5, 10, 28, 4, by norm_num, by norm_num⟩
  · exact ⟨12, 15, 28, 8, by norm_num, by norm_num⟩
  · exact ⟨8, 19, 26, 8, by norm_num, by norm_num⟩
  · exact ⟨9, 22, 24, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 14, 28, 5, by norm_num, by norm_num⟩
  · exact ⟨14, 7, 30, 6, by norm_num, by norm_num⟩
  · exact ⟨15, 19, 28, 9, by norm_num, by norm_num⟩
  · exact ⟨15, 7, 31, 12, by norm_num, by norm_num⟩
  · exact ⟨12, 19, 28, 12, by norm_num, by norm_num⟩
  · exact ⟨18, 12, 31, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 19, 27, 3, by norm_num, by norm_num⟩
  · exact ⟨9, 4, 30, 2, by norm_num, by norm_num⟩
  · exact ⟨26, 16, 35, 14, by norm_num, by norm_num⟩
  · exact ⟨41, 29, 43, 20, by norm_num, by norm_num⟩
  · exact ⟨10, 19, 28, 8, by norm_num, by norm_num⟩
  · exact ⟨14, 15, 30, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 6, 31, 9, by norm_num, by norm_num⟩
  · exact ⟨11, 22, 27, 9, by norm_num, by norm_num⟩
  · exact ⟨5, 12, 30, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 25, 25, 10, by norm_num, by norm_num⟩
  · exact ⟨12, 16, 30, 5, by norm_num, by norm_num⟩
  · exact ⟨6, 0, 31, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 31, 3, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 31, 4, by norm_num, by norm_num⟩
  · exact ⟨11, 25, 26, 11, by norm_num, by norm_num⟩
  · exact ⟨10, 13, 31, 5, by norm_num, by norm_num⟩
  · exact ⟨20, 2, 34, 5, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 31, 0, by norm_num, by norm_num⟩
  · exact ⟨11, 15, 31, 0, by norm_num, by norm_num⟩
  · exact ⟨12, 16, 31, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 24, 27, 8, by norm_num, by norm_num⟩
  · exact ⟨14, 7, 33, 9, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 31, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 16, 31, 6, by norm_num, by norm_num⟩
  · exact ⟨26, 9, 37, 3, by norm_num, by norm_num⟩
  · exact ⟨2, 23, 28, 2, by norm_num, by norm_num⟩
  · exact ⟨12, 7, 33, 5, by norm_num, by norm_num⟩
  · exact ⟨15, 13, 33, 2, by norm_num, by norm_num⟩
  · exact ⟨12, 13, 33, 11, by norm_num, by norm_num⟩
  · exact ⟨6, 18, 31, 2, by norm_num, by norm_num⟩
  · exact ⟨23, 16, 37, 19, by norm_num, by norm_num⟩
  · exact ⟨14, 6, 34, 9, by norm_num, by norm_num⟩
  · exact ⟨14, 19, 32, 8, by norm_num, by norm_num⟩
  · exact ⟨14, 22, 31, 10, by norm_num, by norm_num⟩
  · exact ⟨26, 28, 32, 5, by norm_num, by norm_num⟩
  · exact ⟨18, 28, 28, 9, by norm_num, by norm_num⟩
  · exact ⟨12, 6, 34, 5, by norm_num, by norm_num⟩
  · exact ⟨17, 28, 28, 10, by norm_num, by norm_num⟩
  · exact ⟨9, 21, 31, 2, by norm_num, by norm_num⟩
  · exact ⟨9, 4, 34, 0, by norm_num, by norm_num⟩

theorem small_83_2 (k : ℕ) (hlo : 120 ≤ k) (hhi : k < 180) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 4 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨6, 0, 34, 5, by norm_num, by norm_num⟩
  · exact ⟨20, 15, 36, 14, by norm_num, by norm_num⟩
  · exact ⟨2, 19, 32, 2, by norm_num, by norm_num⟩
  · exact ⟨14, 15, 34, 0, by norm_num, by norm_num⟩
  · exact ⟨20, 12, 36, 5, by norm_num, by norm_num⟩
  · exact ⟨22, 28, 31, 8, by norm_num, by norm_num⟩
  · exact ⟨5, 12, 34, 0, by norm_num, by norm_num⟩
  · exact ⟨17, 0, 36, 8, by norm_num, by norm_num⟩
  · exact ⟨9, 19, 33, 8, by norm_num, by norm_num⟩
  · exact ⟨11, 7, 35, 2, by norm_num, by norm_num⟩
  · exact ⟨14, 13, 35, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 15, 34, 3, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 35, 8, by norm_num, by norm_num⟩
  · exact ⟨9, 28, 28, 0, by norm_num, by norm_num⟩
  · exact ⟨15, 7, 36, 5, by norm_num, by norm_num⟩
  · exact ⟨17, 28, 30, 6, by norm_num, by norm_num⟩
  · exact ⟨15, 13, 36, 11, by norm_num, by norm_num⟩
  · exact ⟨9, 25, 31, 6, by norm_num, by norm_num⟩
  · exact ⟨6, 18, 34, 5, by norm_num, by norm_num⟩
  · exact ⟨25, 28, 34, 8, by norm_num, by norm_num⟩
  · exact ⟨15, 25, 33, 14, by norm_num, by norm_num⟩
  · exact ⟨17, 3, 37, 0, by norm_num, by norm_num⟩
  · exact ⟨4, 19, 34, 2, by norm_num, by norm_num⟩
  · exact ⟨9, 10, 36, 8, by norm_num, by norm_num⟩
  · exact ⟨5, 6, 36, 2, by norm_num, by norm_num⟩
  · exact ⟨15, 1, 37, 6, by norm_num, by norm_num⟩
  · exact ⟨17, 15, 37, 12, by norm_num, by norm_num⟩
  · exact ⟨9, 28, 30, 8, by norm_num, by norm_num⟩
  · exact ⟨14, 22, 35, 14, by norm_num, by norm_num⟩
  · exact ⟨17, 14, 37, 5, by norm_num, by norm_num⟩
  · exact ⟨23, 16, 41, 23, by norm_num, by norm_num⟩
  · exact ⟨8, 15, 36, 8, by norm_num, by norm_num⟩
  · exact ⟨13, 10, 37, 5, by norm_num, by norm_num⟩
  · exact ⟨14, 24, 34, 9, by norm_num, by norm_num⟩
  · exact ⟨11, 10, 37, 7, by norm_num, by norm_num⟩
  · exact ⟨7, 1, 37, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 37, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 23, 34, 2, by norm_num, by norm_num⟩
  · exact ⟨7, 28, 31, 5, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 37, 3, by norm_num, by norm_num⟩
  · exact ⟨20, 9, 39, 5, by norm_num, by norm_num⟩
  · exact ⟨17, 28, 33, 9, by norm_num, by norm_num⟩
  · exact ⟨14, 19, 37, 13, by norm_num, by norm_num⟩
  · exact ⟨21, 25, 36, 5, by norm_num, by norm_num⟩
  · exact ⟨20, 19, 38, 8, by norm_num, by norm_num⟩
  · exact ⟨8, 29, 31, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 30, 30, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 38, 8, by norm_num, by norm_num⟩
  · exact ⟨14, 27, 34, 12, by norm_num, by norm_num⟩
  · exact ⟨18, 16, 39, 14, by norm_num, by norm_num⟩
  · exact ⟨17, 23, 37, 14, by norm_num, by norm_num⟩
  · exact ⟨5, 27, 33, 2, by norm_num, by norm_num⟩
  · exact ⟨19, 1, 40, 11, by norm_num, by norm_num⟩
  · exact ⟨20, 22, 39, 18, by norm_num, by norm_num⟩
  · exact ⟨21, 31, 34, 15, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 31, 0, by norm_num, by norm_num⟩
  · exact ⟨21, 16, 40, 12, by norm_num, by norm_num⟩
  · exact ⟨18, 31, 34, 18, by norm_num, by norm_num⟩
  · exact ⟨23, 31, 35, 14, by norm_num, by norm_num⟩
  · exact ⟨9, 1, 39, 8, by norm_num, by norm_num⟩

theorem small_83_3 (k : ℕ) (hlo : 180 ≤ k) (hhi : k < 240) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 4 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨5, 20, 37, 5, by norm_num, by norm_num⟩
  · exact ⟨8, 31, 31, 7, by norm_num, by norm_num⟩
  · exact ⟨13, 28, 34, 2, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 39, 0, by norm_num, by norm_num⟩
  · exact ⟨22, 19, 40, 8, by norm_num, by norm_num⟩
  · exact ⟨8, 12, 39, 8, by norm_num, by norm_num⟩
  · exact ⟨5, 24, 36, 2, by norm_num, by norm_num⟩
  · exact ⟨14, 16, 39, 0, by norm_num, by norm_num⟩
  · exact ⟨24, 25, 39, 5, by norm_num, by norm_num⟩
  · exact ⟨14, 4, 40, 1, by norm_num, by norm_num⟩
  · exact ⟨14, 8, 40, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 3, 40, 9, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 40, 2, by norm_num, by norm_num⟩
  · exact ⟨12, 7, 40, 0, by norm_num, by norm_num⟩
  · exact ⟨10, 4, 40, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 16, 39, 3, by norm_num, by norm_num⟩
  · exact ⟨9, 7, 40, 3, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 40, 6, by norm_num, by norm_num⟩
  · exact ⟨24, 16, 42, 5, by norm_num, by norm_num⟩
  · exact ⟨36, 15, 52, 32, by norm_num, by norm_num⟩
  · exact ⟨8, 22, 38, 5, by norm_num, by norm_num⟩
  · exact ⟨17, 27, 37, 6, by norm_num, by norm_num⟩
  · exact ⟨20, 30, 36, 5, by norm_num, by norm_num⟩
  · exact ⟨15, 28, 37, 15, by norm_num, by norm_num⟩
  · exact ⟨5, 30, 34, 0, by norm_num, by norm_num⟩
  · exact ⟨35, 23, 46, 5, by norm_num, by norm_num⟩
  · exact ⟨23, 27, 39, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 15, 40, 2, by norm_num, by norm_num⟩
  · exact ⟨20, 4, 43, 16, by norm_num, by norm_num⟩
  · exact ⟨14, 33, 33, 11, by norm_num, by norm_num⟩
  · exact ⟨17, 19, 41, 14, by norm_num, by norm_num⟩
  · exact ⟨5, 21, 39, 2, by norm_num, by norm_num⟩
  · exact ⟨20, 2, 43, 14, by norm_num, by norm_num⟩
  · exact ⟨0, 31, 34, 0, by norm_num, by norm_num⟩
  · exact ⟨25, 34, 37, 17, by norm_num, by norm_num⟩
  · exact ⟨6, 22, 39, 2, by norm_num, by norm_num⟩
  · exact ⟨32, 7, 47, 11, by norm_num, by norm_num⟩
  · exact ⟨7, 19, 40, 5, by norm_num, by norm_num⟩
  · exact ⟨21, 13, 43, 12, by norm_num, by norm_num⟩
  · exact ⟨26, 35, 37, 17, by norm_num, by norm_num⟩
  · exact ⟨8, 20, 40, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 24, 39, 5, by norm_num, by norm_num⟩
  · exact ⟨17, 30, 37, 9, by norm_num, by norm_num⟩
  · exact ⟨20, 4, 44, 17, by norm_num, by norm_num⟩
  · exact ⟨11, 3, 42, 5, by norm_num, by norm_num⟩
  · exact ⟨17, 28, 39, 15, by norm_num, by norm_num⟩
  · exact ⟨44, 19, 54, 18, by norm_num, by norm_num⟩
  · exact ⟨17, 34, 34, 4, by norm_num, by norm_num⟩
  · exact ⟨5, 0, 42, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 42, 3, by norm_num, by norm_num⟩
  · exact ⟨6, 25, 39, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 42, 3, by norm_num, by norm_num⟩
  · exact ⟨14, 6, 43, 12, by norm_num, by norm_num⟩
  · exact ⟨20, 30, 39, 14, by norm_num, by norm_num⟩
  · exact ⟨13, 34, 34, 8, by norm_num, by norm_num⟩
  · exact ⟨6, 31, 36, 2, by norm_num, by norm_num⟩
  · exact ⟨14, 0, 43, 6, by norm_num, by norm_num⟩
  · exact ⟨26, 37, 37, 19, by norm_num, by norm_num⟩
  · exact ⟨23, 34, 39, 21, by norm_num, by norm_num⟩
  · exact ⟨11, 7, 43, 10, by norm_num, by norm_num⟩

theorem small_83_4 (k : ℕ) (hlo : 240 ≤ k) (hhi : k < 300) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 4 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨6, 16, 42, 5, by norm_num, by norm_num⟩
  · exact ⟨9, 25, 40, 9, by norm_num, by norm_num⟩
  · exact ⟨8, 2, 43, 8, by norm_num, by norm_num⟩
  · exact ⟨9, 4, 43, 3, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 43, 6, by norm_num, by norm_num⟩
  · exact ⟨21, 7, 45, 14, by norm_num, by norm_num⟩
  · exact ⟨5, 18, 42, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 9, 43, 0, by norm_num, by norm_num⟩
  · exact ⟨2, 31, 37, 1, by norm_num, by norm_num⟩
  · exact ⟨8, 28, 39, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 12, 43, 3, by norm_num, by norm_num⟩
  · exact ⟨14, 31, 38, 8, by norm_num, by norm_num⟩
  · exact ⟨8, 14, 43, 2, by norm_num, by norm_num⟩
  · exact ⟨24, 34, 39, 14, by norm_num, by norm_num⟩
  · exact ⟨14, 18, 43, 6, by norm_num, by norm_num⟩
  · exact ⟨11, 25, 41, 8, by norm_num, by norm_num⟩
  · exact ⟨8, 16, 43, 4, by norm_num, by norm_num⟩
  · exact ⟨17, 29, 40, 5, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 40, 0, by norm_num, by norm_num⟩
  · exact ⟨9, 22, 42, 2, by norm_num, by norm_num⟩
  · exact ⟨18, 22, 43, 0, by norm_num, by norm_num⟩
  · exact ⟨2, 31, 38, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 19, 43, 4, by norm_num, by norm_num⟩
  · exact ⟨8, 30, 39, 8, by norm_num, by norm_num⟩
  · exact ⟨6, 34, 36, 5, by norm_num, by norm_num⟩
  · exact ⟨2, 28, 40, 1, by norm_num, by norm_num⟩
  · exact ⟨21, 28, 42, 8, by norm_num, by norm_num⟩
  · exact ⟨18, 0, 46, 17, by norm_num, by norm_num⟩
  · exact ⟨12, 21, 43, 5, by norm_num, by norm_num⟩
  · exact ⟨15, 1, 45, 8, by norm_num, by norm_num⟩
  · exact ⟨11, 31, 39, 6, by norm_num, by norm_num⟩
  · exact ⟨17, 36, 36, 8, by norm_num, by norm_num⟩
  · exact ⟨11, 28, 41, 11, by norm_num, by norm_num⟩
  · exact ⟨17, 31, 40, 7, by norm_num, by norm_num⟩
  · exact ⟨9, 25, 42, 5, by norm_num, by norm_num⟩
  · exact ⟨16, 31, 40, 8, by norm_num, by norm_num⟩
  · exact ⟨23, 7, 48, 21, by norm_num, by norm_num⟩
  · exact ⟨5, 34, 37, 1, by norm_num, by norm_num⟩
  · exact ⟨0, 22, 43, 0, by norm_num, by norm_num⟩
  · exact ⟨33, 36, 46, 26, by norm_num, by norm_num⟩
  · exact ⟨22, 28, 43, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 45, 5, by norm_num, by norm_num⟩
  · exact ⟨23, 24, 45, 11, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 45, 6, by norm_num, by norm_num⟩
  · exact ⟨18, 37, 37, 15, by norm_num, by norm_num⟩
  · exact ⟨13, 25, 43, 8, by norm_num, by norm_num⟩
  · exact ⟨8, 27, 42, 8, by norm_num, by norm_num⟩
  · exact ⟨15, 27, 43, 14, by norm_num, by norm_num⟩
  · exact ⟨5, 35, 37, 2, by norm_num, by norm_num⟩
  · exact ⟨4, 31, 40, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 34, 38, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 15, 45, 2, by norm_num, by norm_num⟩
  · exact ⟨13, 4, 46, 8, by norm_num, by norm_num⟩
  · exact ⟨13, 1, 46, 5, by norm_num, by norm_num⟩
  · exact ⟨29, 21, 48, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 1, 46, 7, by norm_num, by norm_num⟩
  · exact ⟨45, 46, 51, 35, by norm_num, by norm_num⟩
  · exact ⟨9, 6, 46, 8, by norm_num, by norm_num⟩
  · exact ⟨5, 32, 40, 2, by norm_num, by norm_num⟩
  · exact ⟨26, 37, 43, 25, by norm_num, by norm_num⟩

theorem small_83_5 (k : ℕ) (hlo : 300 ≤ k) (hhi : k < 360) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 4 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨3, 1, 46, 3, by norm_num, by norm_num⟩
  · exact ⟨4, 7, 46, 2, by norm_num, by norm_num⟩
  · exact ⟨13, 28, 43, 11, by norm_num, by norm_num⟩
  · exact ⟨17, 18, 46, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 31, 41, 2, by norm_num, by norm_num⟩
  · exact ⟨17, 1, 47, 2, by norm_num, by norm_num⟩
  · exact ⟨13, 16, 46, 2, by norm_num, by norm_num⟩
  · exact ⟨12, 37, 37, 3, by norm_num, by norm_num⟩
  · exact ⟨20, 3, 48, 14, by norm_num, by norm_num⟩
  · exact ⟨8, 15, 46, 0, by norm_num, by norm_num⟩
  · exact ⟨32, 27, 52, 30, by norm_num, by norm_num⟩
  · exact ⟨12, 34, 40, 9, by norm_num, by norm_num⟩
  · exact ⟨26, 38, 40, 5, by norm_num, by norm_num⟩
  · exact ⟨17, 9, 48, 17, by norm_num, by norm_num⟩
  · exact ⟨11, 31, 42, 9, by norm_num, by norm_num⟩
  · exact ⟨12, 31, 42, 2, by norm_num, by norm_num⟩
  · exact ⟨12, 19, 46, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 34, 40, 1, by norm_num, by norm_num⟩
  · exact ⟨5, 34, 40, 4, by norm_num, by norm_num⟩
  · exact ⟨9, 19, 46, 3, by norm_num, by norm_num⟩
  · exact ⟨5, 29, 43, 2, by norm_num, by norm_num⟩
  · exact ⟨32, 7, 52, 16, by norm_num, by norm_num⟩
  · exact ⟨30, 4, 52, 21, by norm_num, by norm_num⟩
  · exact ⟨23, 36, 43, 21, by norm_num, by norm_num⟩
  · exact ⟨17, 37, 39, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 13, 47, 5, by norm_num, by norm_num⟩
  · exact ⟨15, 31, 43, 6, by norm_num, by norm_num⟩
  · exact ⟨17, 32, 43, 11, by norm_num, by norm_num⟩
  · exact ⟨5, 30, 43, 3, by norm_num, by norm_num⟩
  · exact ⟨17, 10, 48, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 28, 44, 2, by norm_num, by norm_num⟩
  · exact ⟨26, 23, 49, 17, by norm_num, by norm_num⟩
  · exact ⟨22, 34, 43, 8, by norm_num, by norm_num⟩
  · exact ⟨2, 22, 46, 1, by norm_num, by norm_num⟩
  · exact ⟨17, 30, 45, 17, by norm_num, by norm_num⟩
  · exact ⟨27, 37, 46, 27, by norm_num, by norm_num⟩
  · exact ⟨7, 31, 43, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 31, 43, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 3, 48, 8, by norm_num, by norm_num⟩
  · exact ⟨9, 24, 46, 8, by norm_num, by norm_num⟩
  · exact ⟨19, 13, 49, 14, by norm_num, by norm_num⟩
  · exact ⟨17, 14, 49, 17, by norm_num, by norm_num⟩
  · exact ⟨23, 26, 49, 23, by norm_num, by norm_num⟩
  · exact ⟨14, 22, 47, 8, by norm_num, by norm_num⟩
  · exact ⟨12, 34, 42, 5, by norm_num, by norm_num⟩
  · exact ⟨25, 40, 40, 8, by norm_num, by norm_num⟩
  · exact ⟨5, 12, 48, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 15, 48, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 25, 46, 1, by norm_num, by norm_num⟩
  · exact ⟨15, 6, 49, 11, by norm_num, by norm_num⟩
  · exact ⟨23, 28, 47, 5, by norm_num, by norm_num⟩
  · exact ⟨24, 28, 48, 17, by norm_num, by norm_num⟩
  · exact ⟨32, 17, 55, 29, by norm_num, by norm_num⟩
  · exact ⟨2, 22, 47, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 26, 46, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 33, 43, 5, by norm_num, by norm_num⟩
  · exact ⟨47, 15, 60, 5, by norm_num, by norm_num⟩
  · exact ⟨32, 16, 55, 28, by norm_num, by norm_num⟩
  · exact ⟨24, 25, 49, 15, by norm_num, by norm_num⟩
  · exact ⟨23, 5, 52, 23, by norm_num, by norm_num⟩

theorem small_83_6 (k : ℕ) (hlo : 360 ≤ k) (hhi : k < 417) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 4 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨8, 19, 48, 6, by norm_num, by norm_num⟩
  · exact ⟨9, 7, 49, 6, by norm_num, by norm_num⟩
  · exact ⟨17, 13, 50, 17, by norm_num, by norm_num⟩
  · exact ⟨17, 30, 46, 12, by norm_num, by norm_num⟩
  · exact ⟨11, 12, 49, 3, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 49, 2, by norm_num, by norm_num⟩
  · exact ⟨50, 48, 54, 29, by norm_num, by norm_num⟩
  · exact ⟨8, 13, 49, 7, by norm_num, by norm_num⟩
  · exact ⟨5, 25, 47, 2, by norm_num, by norm_num⟩
  · exact ⟨17, 4, 50, 8, by norm_num, by norm_num⟩
  · exact ⟨17, 1, 50, 5, by norm_num, by norm_num⟩
  · exact ⟨9, 15, 49, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 36, 42, 2, by norm_num, by norm_num⟩
  · exact ⟨23, 31, 47, 8, by norm_num, by norm_num⟩
  · exact ⟨11, 39, 40, 9, by norm_num, by norm_num⟩
  · exact ⟨12, 39, 40, 2, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 51, 17, by norm_num, by norm_num⟩
  · exact ⟨29, 13, 55, 28, by norm_num, by norm_num⟩
  · exact ⟨23, 15, 52, 21, by norm_num, by norm_num⟩
  · exact ⟨21, 1, 51, 8, by norm_num, by norm_num⟩
  · exact ⟨14, 36, 43, 6, by norm_num, by norm_num⟩
  · exact ⟨15, 21, 49, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 34, 44, 5, by norm_num, by norm_num⟩
  · exact ⟨17, 16, 50, 2, by norm_num, by norm_num⟩
  · exact ⟨2, 19, 49, 1, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 50, 2, by norm_num, by norm_num⟩
  · exact ⟨35, 15, 55, 12, by norm_num, by norm_num⟩
  · exact ⟨25, 10, 52, 8, by norm_num, by norm_num⟩
  · exact ⟨11, 31, 46, 1, by norm_num, by norm_num⟩
  · exact ⟨10, 31, 46, 2, by norm_num, by norm_num⟩
  · exact ⟨20, 34, 46, 13, by norm_num, by norm_num⟩
  · exact ⟨15, 24, 49, 11, by norm_num, by norm_num⟩
  · exact ⟨23, 28, 49, 7, by norm_num, by norm_num⟩
  · exact ⟨14, 37, 43, 1, by norm_num, by norm_num⟩
  · exact ⟨17, 1, 51, 0, by norm_num, by norm_num⟩
  · exact ⟨21, 27, 49, 2, by norm_num, by norm_num⟩
  · exact ⟨24, 12, 52, 5, by norm_num, by norm_num⟩
  · exact ⟨17, 10, 51, 3, by norm_num, by norm_num⟩
  · exact ⟨10, 37, 43, 5, by norm_num, by norm_num⟩
  · exact ⟨20, 40, 42, 9, by norm_num, by norm_num⟩
  · exact ⟨5, 23, 49, 2, by norm_num, by norm_num⟩
  · exact ⟨27, 28, 51, 17, by norm_num, by norm_num⟩
  · exact ⟨21, 12, 52, 14, by norm_num, by norm_num⟩
  · exact ⟨11, 4, 51, 9, by norm_num, by norm_num⟩
  · exact ⟨12, 4, 51, 2, by norm_num, by norm_num⟩
  · exact ⟨9, 28, 48, 8, by norm_num, by norm_num⟩
  · exact ⟨8, 0, 51, 8, by norm_num, by norm_num⟩
  · exact ⟨11, 39, 42, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 31, 47, 2, by norm_num, by norm_num⟩
  · exact ⟨17, 10, 52, 16, by norm_num, by norm_num⟩
  · exact ⟨7, 25, 49, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 25, 49, 0, by norm_num, by norm_num⟩
  · exact ⟨20, 22, 51, 12, by norm_num, by norm_num⟩
  · exact ⟨14, 34, 46, 1, by norm_num, by norm_num⟩
  · exact ⟨21, 40, 43, 3, by norm_num, by norm_num⟩
  · exact ⟨18, 31, 48, 2, by norm_num, by norm_num⟩
  · exact ⟨18, 6, 52, 5, by norm_num, by norm_num⟩

theorem small_101_0 (k : ℕ) (hhi : k < 39) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 5 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨3, 4, 4, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 6, 9, 2, by norm_num, by norm_num⟩
  · exact ⟨10, 4, 13, 8, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 13, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 10, 12, 0, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 0, 13, 3, by norm_num, by norm_num⟩
  · exact ⟨12, 1, 16, 0, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 13, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 10, 15, 3, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 15, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 16, 6, by norm_num, by norm_num⟩
  · exact ⟨11, 0, 18, 8, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 16, 1, by norm_num, by norm_num⟩
  · exact ⟨21, 15, 22, 5, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 17, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 12, 16, 3, by norm_num, by norm_num⟩
  · exact ⟨5, 3, 18, 5, by norm_num, by norm_num⟩
  · exact ⟨35, 26, 40, 32, by norm_num, by norm_num⟩
  · exact ⟨9, 7, 19, 6, by norm_num, by norm_num⟩
  · exact ⟨14, 4, 21, 0, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 22, 10, by norm_num, by norm_num⟩
  · exact ⟨11, 12, 19, 3, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 19, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 13, 18, 3, by norm_num, by norm_num⟩
  · exact ⟨8, 13, 19, 7, by norm_num, by norm_num⟩
  · exact ⟨9, 1, 21, 2, by norm_num, by norm_num⟩
  · exact ⟨16, 4, 25, 14, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 21, 3, by norm_num, by norm_num⟩
  · exact ⟨9, 15, 19, 2, by norm_num, by norm_num⟩
  · exact ⟨9, 3, 22, 5, by norm_num, by norm_num⟩
  · exact ⟨14, 2, 25, 14, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 22, 3, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 22, 7, by norm_num, by norm_num⟩
  · exact ⟨6, 13, 21, 5, by norm_num, by norm_num⟩
  · exact ⟨15, 10, 24, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 1, 24, 9, by norm_num, by norm_num⟩
  · exact ⟨9, 13, 22, 3, by norm_num, by norm_num⟩
  · exact ⟨6, 13, 22, 6, by norm_num, by norm_num⟩

theorem small_155_0 (k : ℕ) (hhi : k < 39) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 8 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨5, 4, 6, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 0, 9, 5, by norm_num, by norm_num⟩
  · exact ⟨6, 3, 10, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 10, 0, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 12, 5, by norm_num, by norm_num⟩
  · exact ⟨13, 1, 16, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 3, 13, 0, by norm_num, by norm_num⟩
  · exact ⟨11, 1, 16, 7, by norm_num, by norm_num⟩
  · exact ⟨18, 12, 19, 2, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 14, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 11, 13, 2, by norm_num, by norm_num⟩
  · exact ⟨12, 13, 15, 5, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 16, 3, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 15, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 13, 14, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 6, 19, 9, by norm_num, by norm_num⟩
  · exact ⟨8, 3, 18, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 10, 17, 5, by norm_num, by norm_num⟩
  · exact ⟨13, 16, 16, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 9, 18, 5, by norm_num, by norm_num⟩
  · exact ⟨6, 0, 19, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 19, 3, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 19, 4, by norm_num, by norm_num⟩
  · exact ⟨17, 3, 24, 11, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 20, 2, by norm_num, by norm_num⟩
  · exact ⟨12, 4, 22, 9, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 19, 0, by norm_num, by norm_num⟩
  · exact ⟨11, 15, 19, 0, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 21, 2, by norm_num, by norm_num⟩
  · exact ⟨14, 15, 22, 12, by norm_num, by norm_num⟩
  · exact ⟨15, 10, 25, 15, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 19, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 0, 22, 0, by norm_num, by norm_num⟩
  · exact ⟨32, 24, 31, 0, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 22, 7, by norm_num, by norm_num⟩
  · exact ⟨14, 13, 23, 5, by norm_num, by norm_num⟩
  · exact ⟨20, 4, 28, 13, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 23, 8, by norm_num, by norm_num⟩
  · exact ⟨6, 18, 19, 2, by norm_num, by norm_num⟩

theorem small_209_0 (k : ℕ) (hhi : k < 39) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 11 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨2, 1, 6, 0, by norm_num, by norm_num⟩
  · exact ⟨7, 1, 10, 5, by norm_num, by norm_num⟩
  · exact ⟨24, 9, 28, 20, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 10, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 3, 12, 5, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 13, 6, by norm_num, by norm_num⟩
  · exact ⟨12, 1, 16, 6, by norm_num, by norm_num⟩
  · exact ⟨9, 7, 15, 8, by norm_num, by norm_num⟩
  · exact ⟨5, 9, 13, 0, by norm_num, by norm_num⟩
  · exact ⟨4, 10, 13, 2, by norm_num, by norm_num⟩
  · exact ⟨9, 13, 13, 6, by norm_num, by norm_num⟩
  · exact ⟨5, 12, 13, 3, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 16, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 13, 14, 2, by norm_num, by norm_num⟩
  · exact ⟨7, 10, 16, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 16, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 17, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 13, 16, 4, by norm_num, by norm_num⟩
  · exact ⟨8, 9, 18, 2, by norm_num, by norm_num⟩
  · exact ⟨14, 4, 21, 6, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 19, 1, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 19, 4, by norm_num, by norm_num⟩
  · exact ⟨8, 16, 16, 7, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 19, 4, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 20, 2, by norm_num, by norm_num⟩
  · exact ⟨17, 9, 24, 11, by norm_num, by norm_num⟩
  · exact ⟨13, 16, 19, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 15, 18, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 16, 19, 7, by norm_num, by norm_num⟩
  · exact ⟨12, 13, 21, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 17, 19, 8, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 21, 0, by norm_num, by norm_num⟩
  · exact ⟨4, 1, 22, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 16, 19, 3, by norm_num, by norm_num⟩
  · exact ⟨5, 9, 22, 3, by norm_num, by norm_num⟩
  · exact ⟨11, 14, 22, 8, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 23, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 19, 20, 11, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 23, 8, by norm_num, by norm_num⟩

theorem small_263_0 (k : ℕ) (hhi : k < 39) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 14 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨5, 1, 8, 5, by norm_num, by norm_num⟩
  · exact ⟨9, 7, 10, 3, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 10, 6, by norm_num, by norm_num⟩
  · exact ⟨8, 3, 12, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 12, 0, by norm_num, by norm_num⟩
  · exact ⟨6, 3, 13, 5, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 13, 3, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 13, 1, by norm_num, by norm_num⟩
  · exact ⟨8, 0, 15, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 15, 3, by norm_num, by norm_num⟩
  · exact ⟨15, 3, 19, 2, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 19, 11, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 16, 1, by norm_num, by norm_num⟩
  · exact ⟨5, 8, 16, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 0, 19, 9, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 17, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 13, 15, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 18, 0, by norm_num, by norm_num⟩
  · exact ⟨9, 10, 18, 2, by norm_num, by norm_num⟩
  · exact ⟨14, 3, 21, 5, by norm_num, by norm_num⟩
  · exact ⟨8, 15, 16, 6, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 19, 0, by norm_num, by norm_num⟩
  · exact ⟨7, 10, 19, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 1, 21, 6, by norm_num, by norm_num⟩
  · exact ⟨26, 7, 30, 12, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 19, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 15, 18, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 0, 21, 5, by norm_num, by norm_num⟩
  · exact ⟨41, 22, 44, 26, by norm_num, by norm_num⟩
  · exact ⟨11, 7, 22, 1, by norm_num, by norm_num⟩
  · exact ⟨9, 4, 22, 0, by norm_num, by norm_num⟩
  · exact ⟨6, 0, 22, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 18, 19, 9, by norm_num, by norm_num⟩
  · exact ⟨0, 16, 19, 0, by norm_num, by norm_num⟩
  · exact ⟨14, 15, 22, 0, by norm_num, by norm_num⟩
  · exact ⟨14, 19, 20, 8, by norm_num, by norm_num⟩
  · exact ⟨12, 7, 24, 8, by norm_num, by norm_num⟩
  · exact ⟨5, 12, 22, 0, by norm_num, by norm_num⟩
  · exact ⟨29, 19, 33, 18, by norm_num, by norm_num⟩

theorem small_317_0 (k : ℕ) (hhi : k < 38) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 17 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨3, 1, 7, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 9, 3, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 10, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 10, 3, by norm_num, by norm_num⟩
  · exact ⟨11, 12, 12, 8, by norm_num, by norm_num⟩
  · exact ⟨8, 9, 12, 2, by norm_num, by norm_num⟩
  · exact ⟨0, 4, 13, 0, by norm_num, by norm_num⟩
  · exact ⟨6, 9, 13, 5, by norm_num, by norm_num⟩
  · exact ⟨14, 5, 19, 11, by norm_num, by norm_num⟩
  · exact ⟨17, 6, 21, 11, by norm_num, by norm_num⟩
  · exact ⟨8, 0, 16, 3, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 16, 0, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 16, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 1, 19, 10, by norm_num, by norm_num⟩
  · exact ⟨5, 12, 15, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 11, 16, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 14, 16, 2, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 18, 0, by norm_num, by norm_num⟩
  · exact ⟨9, 3, 19, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 13, 17, 5, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 18, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 8, 19, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 3, 21, 8, by norm_num, by norm_num⟩
  · exact ⟨15, 4, 24, 14, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 20, 5, by norm_num, by norm_num⟩
  · exact ⟨14, 9, 22, 6, by norm_num, by norm_num⟩
  · exact ⟨8, 0, 21, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 21, 3, by norm_num, by norm_num⟩
  · exact ⟨8, 16, 18, 3, by norm_num, by norm_num⟩
  · exact ⟨17, 1, 25, 10, by norm_num, by norm_num⟩
  · exact ⟨6, 10, 21, 2, by norm_num, by norm_num⟩
  · exact ⟨7, 4, 22, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 22, 0, by norm_num, by norm_num⟩
  · exact ⟨13, 19, 19, 8, by norm_num, by norm_num⟩
  · exact ⟨5, 13, 21, 0, by norm_num, by norm_num⟩
  · exact ⟨14, 16, 22, 7, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 23, 5, by norm_num, by norm_num⟩
  · exact ⟨14, 17, 22, 8, by norm_num, by norm_num⟩

/-- The classes `n ≡ 7 (mod 18)`, split by the residue modulo `324`. -/
theorem class_7 (h1 : H1) (n : ℕ) (h : n % 18 = 7) :
    ∃ m x y z : ℕ, z ≤ m ∧ (n : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  obtain ⟨k, i, hi, rfl⟩ : ∃ k i : ℕ, i < 18 ∧ n = 324 * k + (18 * i + 7) :=
    ⟨n / 324, n % 324 / 18, by omega, by omega⟩
  interval_cases i
  · -- n = 324k + 7
    refine ⟨36 * k + 1297, 6 * k + 198, 36 * k + 1298, 6 * k + 234, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 25: left as hypothesis H1
    exact h1 _ (Or.inl (by omega))
  · -- n = 324k + 43
    refine ⟨18 * k + 7381, 4 * k + 1600, 18 * k + 7385, 4 * k + 1681, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 61
    refine ⟨12 * k + 436, 2 * k + 54, 12 * k + 437, 2 * k + 90, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 79
    by_cases hk : 4 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
      refine ⟨12 * j + 24, 9 * j + 23, 12 * j + 15, 9 * j + 7, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 4 := by omega
      interval_cases k
      · exact ⟨3, 2, 5, 3, by norm_num, by norm_num⟩
      · exact ⟨4, 5, 7, 1, by norm_num, by norm_num⟩
      · exact ⟨1, 6, 8, 0, by norm_num, by norm_num⟩
      · exact ⟨6, 0, 11, 4, by norm_num, by norm_num⟩
  · -- n = 324k + 97
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨18 * j + 31, 12 * j + 17, 18 * j + 35, 12 * j + 26, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨3, 0, 5, 1, by norm_num, by norm_num⟩
  · -- n = 324k + 115
    refine ⟨36 * k + 1309, 6 * k + 200, 36 * k + 1310, 6 * k + 236, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 133
    by_cases hk : 5 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
      refine ⟨4 * j + 15, 3 * j + 17, 4 * j + 6, 3 * j + 1, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 5 := by omega
      interval_cases k
      · exact ⟨0, 2, 5, 0, by norm_num, by norm_num⟩
      · exact ⟨6, 2, 9, 4, by norm_num, by norm_num⟩
      · exact ⟨6, 8, 8, 3, by norm_num, by norm_num⟩
      · exact ⟨7, 8, 10, 4, by norm_num, by norm_num⟩
      · exact ⟨3, 5, 11, 0, by norm_num, by norm_num⟩
  · -- n = 324k + 151
    refine ⟨18 * k + 16, 12 * k + 7, 18 * k + 20, 12 * k + 16, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 169
    refine ⟨36 * k + 1315, 6 * k + 201, 36 * k + 1316, 6 * k + 237, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 187
    by_cases hk : 3 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
      refine ⟨12 * j + 16, 9 * j + 17, 12 * j + 7, 9 * j + 1, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 3 := by omega
      interval_cases k
      · exact ⟨1, 4, 5, 1, by norm_num, by norm_num⟩
      · exact ⟨1, 0, 8, 0, by norm_num, by norm_num⟩
      · exact ⟨5, 8, 8, 4, by norm_num, by norm_num⟩
  · -- n = 324k + 205
    refine ⟨18 * k + 19, 12 * k + 9, 18 * k + 23, 12 * k + 18, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 223
    refine ⟨12 * k + 442, 2 * k + 55, 12 * k + 443, 2 * k + 91, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 241
    refine ⟨9 * k + 3661, 4 * k + 1590, 9 * k + 3677, 4 * k + 1671, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 259
    refine ⟨18 * k + 22, 12 * k + 11, 18 * k + 26, 12 * k + 20, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 277
    refine ⟨36 * k + 1327, 6 * k + 203, 36 * k + 1328, 6 * k + 239, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 295
    by_cases hk : 3 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
      refine ⟨12 * j + 20, 9 * j + 20, 12 * j + 11, 9 * j + 4, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 3 := by omega
      interval_cases k
      · exact ⟨6, 0, 8, 1, by norm_num, by norm_num⟩
      · exact ⟨12, 11, 14, 12, by norm_num, by norm_num⟩
      · exact ⟨1, 6, 9, 1, by norm_num, by norm_num⟩
  · -- n = 324k + 313
    refine ⟨18 * k + 25, 12 * k + 13, 18 * k + 29, 12 * k + 22, by omega, ?_⟩
    push_cast
    ring

/-- The classes `n ≡ 11 (mod 18)`, split by the residue modulo `324`. -/
theorem class_11 (h1 : H1) (n : ℕ) (h : n % 18 = 11) :
    ∃ m x y z : ℕ, z ≤ m ∧ (n : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  obtain ⟨k, i, hi, rfl⟩ : ∃ k i : ℕ, i < 18 ∧ n = 324 * k + (18 * i + 11) :=
    ⟨n / 324, n % 324 / 18, by omega, by omega⟩
  interval_cases i
  · -- n = 324k + 11
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨18 * j + 11, 12 * j + 11, 18 * j + 7, 12 * j + 2, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨2, 0, 3, 2, by norm_num, by norm_num⟩
  · -- n = 324k + 29
    by_cases hk : 2 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      refine ⟨12 * j + 52, 9 * j + 34, 12 * j + 61, 9 * j + 50, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 2 := by omega
      interval_cases k
      · exact ⟨3, 0, 4, 2, by norm_num, by norm_num⟩
      · exact ⟨3, 4, 7, 3, by norm_num, by norm_num⟩
  · -- n = 324k + 47
    by_cases hk : 39 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 39 := ⟨k - 39, by omega⟩
      refine ⟨36 * j + 113, 6 * j + 37, 36 * j + 112, 6 * j + 1, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 39 := by omega
      have hlt : k < 39 := hk'
      exact small_47_0 k hlt
  · -- n = 324k + 65
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨18 * j + 14, 12 * j + 13, 18 * j + 10, 12 * j + 4, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨0, 1, 4, 0, by norm_num, by norm_num⟩
  · -- n = 324k + 83
    by_cases hk : 417 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 417 := ⟨k - 417, by omega⟩
      refine ⟨9 * j + 101, 4 * j + 82, 9 * j + 85, 4 * j + 1, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 417 := by omega
      by_cases hlt : k < 60
      · exact small_83_0 k hlt
      by_cases hlt : k < 120
      · exact small_83_1 k (by omega) hlt
      by_cases hlt : k < 180
      · exact small_83_2 k (by omega) hlt
      by_cases hlt : k < 240
      · exact small_83_3 k (by omega) hlt
      by_cases hlt : k < 300
      · exact small_83_4 k (by omega) hlt
      by_cases hlt : k < 360
      · exact small_83_5 k (by omega) hlt
      have hlt : k < 417 := hk'
      exact small_83_6 k (by omega) hlt
  · -- n = 324k + 101
    by_cases hk : 39 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 39 := ⟨k - 39, by omega⟩
      refine ⟨36 * j + 119, 6 * j + 38, 36 * j + 118, 6 * j + 2, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 39 := by omega
      have hlt : k < 39 := hk'
      exact small_101_0 k hlt
  · -- n = 324k + 119
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨18 * j + 17, 12 * j + 15, 18 * j + 13, 12 * j + 6, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨2, 4, 4, 1, by norm_num, by norm_num⟩
  · -- n = 324k + 137
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨12 * j + 44, 9 * j + 28, 12 * j + 53, 9 * j + 44, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨11, 0, 13, 9, by norm_num, by norm_num⟩
  · -- n = 324k + 155
    by_cases hk : 39 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 39 := ⟨k - 39, by omega⟩
      refine ⟨36 * j + 125, 6 * j + 39, 36 * j + 124, 6 * j + 3, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 39 := by omega
      have hlt : k < 39 := hk'
      exact small_155_0 k hlt
  · -- n = 324k + 173
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨18 * j + 20, 12 * j + 17, 18 * j + 16, 12 * j + 8, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨2, 4, 5, 2, by norm_num, by norm_num⟩
  · -- n = 324k + 191
    by_cases hk : 8 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 8 := ⟨k - 8, by omega⟩
      refine ⟨4 * j + 41, 3 * j + 25, 4 * j + 50, 3 * j + 41, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 8 := by omega
      interval_cases k
      · exact ⟨5, 0, 7, 3, by norm_num, by norm_num⟩
      · exact ⟨8, 3, 10, 0, by norm_num, by norm_num⟩
      · exact ⟨2, 7, 8, 2, by norm_num, by norm_num⟩
      · exact ⟨14, 3, 16, 6, by norm_num, by norm_num⟩
      · exact ⟨8, 10, 10, 1, by norm_num, by norm_num⟩
      · exact ⟨5, 10, 10, 4, by norm_num, by norm_num⟩
      · exact ⟨5, 4, 13, 1, by norm_num, by norm_num⟩
      · exact ⟨5, 8, 13, 5, by norm_num, by norm_num⟩
  · -- n = 324k + 209
    by_cases hk : 39 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 39 := ⟨k - 39, by omega⟩
      refine ⟨36 * j + 131, 6 * j + 40, 36 * j + 130, 6 * j + 4, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 39 := by omega
      have hlt : k < 39 := hk'
      exact small_209_0 k hlt
  · -- n = 324k + 227
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨6 * j + 8, 4 * j + 10, 6 * j + 4, 4 * j + 1, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨2, 3, 6, 2, by norm_num, by norm_num⟩
  · -- n = 324k + 245
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨12 * j + 48, 9 * j + 31, 12 * j + 57, 9 * j + 47, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨3, 4, 6, 2, by norm_num, by norm_num⟩
  · -- n = 324k + 263
    by_cases hk : 39 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 39 := ⟨k - 39, by omega⟩
      refine ⟨36 * j + 137, 6 * j + 41, 36 * j + 136, 6 * j + 5, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 39 := by omega
      have hlt : k < 39 := hk'
      exact small_263_0 k hlt
  · -- n = 324k + 281
    refine ⟨18 * k + 8, 12 * k + 9, 18 * k + 4, 12 * k, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 299: left as hypothesis H1
    exact h1 _ (Or.inr (by omega))
  · -- n = 324k + 317
    by_cases hk : 38 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 38 := ⟨k - 38, by omega⟩
      refine ⟨36 * j + 107, 6 * j + 36, 36 * j + 106, 6 * j, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 38 := by omega
      have hlt : k < 38 := hk'
      exact small_317_0 k hlt

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a351338.main := by
  intro h1 h2 h3 n
  have hcases : n % 6 = 0 ∨ n % 6 = 3 ∨ n % 18 = 1 ∨ n % 18 = 10 ∨ n % 18 = 8 ∨ n % 18 = 17 ∨
      n % 18 = 7 ∨ n % 18 = 11 ∨ (n % 18 = 2 ∨ n % 18 = 16) ∨ (n % 9 = 4 ∨ n % 9 = 5) := by
    omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h
  · -- n = 6k
    obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k := ⟨n / 6, by omega⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, 0, 0, 0, le_refl 0, by norm_num⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨j + 1, j + 2, j, j + 1, le_refl _, ?_⟩
      push_cast
      ring
  · -- n = 6k + 3
    obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 3 := ⟨n / 6, by omega⟩
    by_cases hk : 4 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
      refine ⟨2 * j + 4, j + 4, 2 * j + 3, j, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 4 := by omega
      interval_cases k
      · exact ⟨5, 4, 4, 0, by norm_num, by norm_num⟩
      · exact ⟨0, 1, 2, 0, by norm_num, by norm_num⟩
      · exact ⟨1, 2, 2, 0, by norm_num, by norm_num⟩
      · exact ⟨12, 4, 13, 8, by norm_num, by norm_num⟩
  · -- n = 18k + 1
    obtain ⟨k, rfl⟩ : ∃ k, n = 18 * k + 1 := ⟨n / 18, by omega⟩
    refine ⟨3 * k + 26, 2 * k + 14, 3 * k + 30, 2 * k + 23, by omega, ?_⟩
    push_cast
    ring
  · -- n = 18k + 10
    obtain ⟨k, rfl⟩ : ∃ k, n = 18 * k + 10 := ⟨n / 18, by omega⟩
    refine ⟨3 * k + 32, k + 6, 3 * k + 33, k + 15, by omega, ?_⟩
    push_cast
    ring
  · -- n = 18k + 8
    obtain ⟨k, rfl⟩ : ∃ k, n = 18 * k + 8 := ⟨n / 18, by omega⟩
    by_cases hk : 14 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 14 := ⟨k - 14, by omega⟩
      refine ⟨3 * j + 13, j + 9, 3 * j + 12, j, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 14 := by omega
      interval_cases k
      · exact ⟨0, 0, 2, 0, by norm_num, by norm_num⟩
      · exact ⟨1, 0, 3, 0, by norm_num, by norm_num⟩
      · exact ⟨3, 2, 4, 1, by norm_num, by norm_num⟩
      · exact ⟨1, 0, 4, 1, by norm_num, by norm_num⟩
      · exact ⟨4, 3, 5, 2, by norm_num, by norm_num⟩
      · exact ⟨3, 0, 5, 0, by norm_num, by norm_num⟩
      · exact ⟨2, 0, 5, 1, by norm_num, by norm_num⟩
      · exact ⟨6, 2, 7, 1, by norm_num, by norm_num⟩
      · exact ⟨0, 3, 5, 0, by norm_num, by norm_num⟩
      · exact ⟨3, 2, 6, 3, by norm_num, by norm_num⟩
      · exact ⟨1, 4, 5, 0, by norm_num, by norm_num⟩
      · exact ⟨7, 4, 8, 3, by norm_num, by norm_num⟩
      · exact ⟨0, 2, 6, 0, by norm_num, by norm_num⟩
      · exact ⟨2, 5, 5, 0, by norm_num, by norm_num⟩
  · -- n = 18k + 17
    obtain ⟨k, rfl⟩ : ∃ k, n = 18 * k + 17 := ⟨n / 18, by omega⟩
    by_cases hk : 11 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 11 := ⟨k - 11, by omega⟩
      refine ⟨3 * j + 10, 2 * j + 10, 3 * j + 6, 2 * j + 1, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 11 := by omega
      interval_cases k
      · exact ⟨7, 4, 8, 6, by norm_num, by norm_num⟩
      · exact ⟨0, 2, 3, 0, by norm_num, by norm_num⟩
      · exact ⟨1, 3, 3, 0, by norm_num, by norm_num⟩
      · exact ⟨1, 2, 4, 0, by norm_num, by norm_num⟩
      · exact ⟨1, 3, 4, 1, by norm_num, by norm_num⟩
      · exact ⟨6, 3, 8, 6, by norm_num, by norm_num⟩
      · exact ⟨0, 0, 5, 0, by norm_num, by norm_num⟩
      · exact ⟨2, 3, 5, 1, by norm_num, by norm_num⟩
      · exact ⟨3, 4, 5, 1, by norm_num, by norm_num⟩
      · exact ⟨4, 3, 6, 0, by norm_num, by norm_num⟩
      · exact ⟨3, 2, 6, 0, by norm_num, by norm_num⟩
  · exact class_7 h1 n h
  · exact class_11 h1 n h
  · exact h2 n h
  · exact h3 n h

end OMA.R_oeis_a351338_R1
