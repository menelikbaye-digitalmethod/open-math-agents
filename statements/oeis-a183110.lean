import Mathlib

/-!
# A183110: period length of the orbit of a list of `n` ones under the A092964 list map

Source: https://oeis.org/A183110
Credit: @trnorga

Title: A183110: Period-length of the ultimate periodic behavior of the orbit of a list
[1,1,1,...,1] of n 1's under the mapping defined in the comments.

The mapping (OEIS comment, taken from A092964): one removes the first term `z` of the list and
adds `1` to each of the next `z` terms, appending `1`s if necessary.

Conjecture (OEIS formula section, where it is marked as not yet proved): `a(n) = 1` if
`n = t(k)` and `a(n) = k` if `t(k-1) < n < t(k)`, where `t(k) = k*(k+1)/2` is the k-th
triangular number.

Conventions:
- `step` is the list map, `orbit n j` is its `j`-th iterate applied to the list of `n` ones,
  and `a n` is the smallest eventual period of that orbit, matching the OEIS title
  (period-length of the ultimate periodic behaviour). The infimum of an empty set of natural
  numbers is `0`, so `a n = 0` encodes the case where the orbit never becomes periodic; the
  claim below is therefore not vacuous, it asserts in particular that the orbit does become
  periodic with a positive period.
- The two cases of the OEIS formula are stated as the single equation below, over the range
  `t(k-1) < n <= t(k)` with `k >= 1`: on that range `n = t(k)` is exactly the first case and
  `n < t(k)` is the second, and `1 <= t(k-1) < n` covers `n >= 2`, while `n = 1 = t(1)` is the
  triangular case with `k = 1`.
- A further comment on the entry (A. V. Sutherland) conjectures that `a(n)` is also the length
  of the longest cycle of pebble moves among the partitions of `n` (cf. A201144). That is a
  different identification and is not stated here.
-/

namespace OMA.S_oeis_a183110

/-- One step of the A183110 list map: drop the leading entry `z` and add `1` to each of the
next `z` entries, appending `1`s when fewer than `z` entries remain. -/
def step : List ℕ → List ℕ
  | [] => []
  | z :: rest => (rest.take z).map (fun t => t + 1) ++ rest.drop z ++ List.replicate (z - rest.length) 1

/-- The orbit of the list of `n` ones: its `j`-th iterate under `step`. -/
def orbit (n j : ℕ) : List ℕ := (step^[j]) (List.replicate n 1)

/-- `p` is an eventual period of the orbit of the list of `n` ones. -/
def IsEventualPeriod (n p : ℕ) : Prop :=
  0 < p ∧ ∃ N : ℕ, ∀ j : ℕ, N ≤ j → orbit n (j + p) = orbit n j

/-- A183110(n): the period length of the ultimate periodic behaviour of the orbit of the list
of `n` ones, i.e. the smallest eventual period of that orbit (`0` if there is none). -/
noncomputable def a (n : ℕ) : ℕ := sInf {p : ℕ | IsEventualPeriod n p}

/-- The k-th triangular number `t(k) = k*(k+1)/2`. -/
def tri (k : ℕ) : ℕ := k * (k + 1) / 2

theorem main : ∀ k n : ℕ, 1 ≤ k → tri (k - 1) < n → n ≤ tri k → a n = if n = tri k then 1 else k := by
  sorry

end OMA.S_oeis_a183110
