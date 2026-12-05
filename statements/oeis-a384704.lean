import Mathlib

/-!
# OEIS A384704: smallest k with i odd divisors whose symmetric representation of sigma has j parts

Source: https://oeis.org/A384704
Credit: Sudharsan Rajendiran

A384704 is the triangle `T(i, j)`, `1 <= j <= i`, where `T(i, j)` is the smallest number `k` that has
`i` odd divisors and whose symmetric representation of sigma, SRS(k), has `j` parts, or `-1` when
no such `k` exists. The entry lists these conjectures:
1. all entries `T(i, j)` in columns `j >= 3` are odd;
2. `T(i, 1)/2` is odd for all `i > 1`;
3. `T(i, 1) = 2 T(i, 3)` for all nonprime `i > 3`, for `i = 3`, but not for `i = 8`;
4. `T(i, 2)/2` is odd for all even `i > 2`;
5. `T(i, 3) = A038547(i)` for all nonprime `i > 3`, except `i = 8`, where A038547(i) is the
   smallest number with exactly `i` odd divisors;
6. `T(2i, 2j) = -1` for `j >= 2` and all primes `i >= prime(j+1)`.

Formalization conventions.
* SRS(n) is described by its widths (A249223): row `n` of A237048 is `A237048(n, j) = [j | n]` for
  odd `j` and `[j | n - j/2]` for even `j`, `1 <= j <= rowLen n = floor((sqrt(8n+1) - 1)/2)`; the
  width at step `k` is the alternating partial sum `Sum_{j <= k} (-1)^(j+1) A237048(n, j)`. These
  give the left half of the diagram; the full width profile is this list followed by its reverse,
  and the number of parts (A237271) is the number of maximal runs of nonzero widths in the full
  profile. (These definitions follow the merged statement for A342594.) We checked that this
  reproduces A237271(1..34), and, searching `k <= 60000`, all 55 entries of rows `1..10` of the
  triangle (with `-1` where no `k <= 60000` exists).
* `T i j` is an integer: the least `k >= 1` with the two properties if one exists, else `-1`.
* In conjecture 3 the failure at `i = 8` (`T(8,1) = 210`, `T(8,3) = 135`) is included; in
  conjecture 5 the case `i = 8` is just excluded. `prime(j+1)` is `Nat.nth Nat.Prime j`.
-/

namespace OMA.S_oeis_a384704

/-- The length of row `n` of A237048 and A249223. -/
def rowLen (n : ℕ) : ℕ := (Nat.sqrt (8 * n + 1) - 1) / 2

/-- A237048(n, j). -/
def A237048 (n j : ℕ) : ℤ :=
  if j % 2 = 1 then (if j ∣ n then 1 else 0) else (if j ∣ n - j / 2 then 1 else 0)

/-- A249223(n, k): the partial alternating sum of row `n` of A237048. -/
def W (n k : ℕ) : ℤ := ∑ j ∈ Finset.Icc 1 k, (-1) ^ (j + 1) * A237048 n j

/-- The widths of the symmetric representation of `sigma(n)`, left half then mirrored. -/
def profile (n : ℕ) : List ℤ :=
  ((List.range (rowLen n)).map fun i => W n (i + 1)) ++
    ((List.range (rowLen n)).map fun i => W n (i + 1)).reverse

/-- A237271(n): the number of parts of SRS(n), i.e. maximal runs of nonzero widths. -/
def parts (n : ℕ) : ℕ :=
  ((List.range (profile n).length).filter fun i =>
    (profile n).getD i 0 ≠ 0 ∧ (i = 0 ∨ (profile n).getD (i - 1) 0 = 0)).length

/-- The number of odd divisors of `k`. -/
def oddDiv (k : ℕ) : ℕ := ((Nat.divisors k).filter fun d => d % 2 = 1).card

open Classical in
/-- `T(i, j)`: the least `k >= 1` with `i` odd divisors and SRS(k) having `j` parts, or `-1`. -/
noncomputable def T (i j : ℕ) : ℤ :=
  if h : ∃ k : ℕ, 1 ≤ k ∧ oddDiv k = i ∧ parts k = j then (Nat.find h : ℤ) else -1

/-- A038547(i): the smallest number with exactly `i` odd divisors. -/
noncomputable def A038547 (i : ℕ) : ℤ := (sInf {k : ℕ | 1 ≤ k ∧ oddDiv k = i} : ℕ)

theorem main :
    (∀ i j : ℕ, 3 ≤ j → j ≤ i → Odd (T i j)) ∧
    (∀ i : ℕ, 1 < i → Odd (T i 1 / 2)) ∧
    (T 3 1 = 2 * T 3 3 ∧ (∀ i : ℕ, 3 < i → ¬ i.Prime → i ≠ 8 → T i 1 = 2 * T i 3) ∧
      T 8 1 ≠ 2 * T 8 3) ∧
    (∀ i : ℕ, 2 < i → Even i → Odd (T i 2 / 2)) ∧
    (∀ i : ℕ, 3 < i → ¬ i.Prime → i ≠ 8 → T i 3 = A038547 i) ∧
    (∀ i j : ℕ, 2 ≤ j → i.Prime → Nat.nth Nat.Prime j ≤ i → T (2 * i) (2 * j) = -1) := by
  sorry

end OMA.S_oeis_a384704
