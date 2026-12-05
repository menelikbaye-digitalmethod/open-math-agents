import Mathlib

/-!
# A237590: total number of parts after n stages of the symmetric representation of sigma

Source: https://oeis.org/A237590

The entry: a(n) is the total number of regions (or parts) after n-th stage in the diagram of
the symmetries of sigma described in A236104.

The conjecture stated here, from the COMMENTS of the entry:

  Conjecture: a(n) is the total number of 2-dense sublists of divisors of all positive
  integers <= n. - Omar E. Pol, Oct 07 2026

Formalization notes.
* Offset 1: a(1) = 1, a(2) = 2, a(3) = 4, ...; `main` is stated for every n >= 1.
* The n-th stage of the diagram adds the parts of the symmetric representation of sigma(n), so
  a(n) = A237271(1) + ... + A237271(n), where A237271(k) is the number of parts of the
  symmetric representation of sigma(k). As in the merged statements of A386993 and A386994 in
  this repository, A237271(k) is not formalised through the diagram but through Hartmut F. W.
  Hoft's proved characterization (entry A379288, whose row k lists the odd divisors d of k with
  no divisor j of k in the range d/2 < j < d, and has length A237271(k)): `sigmaParts k`
  counts the odd divisors d of k such that every divisor j < d of k satisfies 2*j <= d.
  `a n` is the sum of `sigmaParts k` over 1 <= k <= n.
* The 2-dense sublists of divisors of k (A384222, A237271): list the divisors of k in
  increasing order and cut between adjacent divisors d < e exactly when e > 2*d; the pieces are
  the maximal sublists whose terms increase by a factor of at most 2. `blockCount k` is the
  number of pieces (`List.splitBy` on the sorted divisor list).
* Both sides were checked in Python against the 64 DATA terms of the entry (1, 2, 4, 5, 7, 8,
  10, 11, 14, 16, ...).
* Remark for the reviewer: for each single k this is Conjecture 2 of A237271 (number of parts
  equals number of 2-dense sublists), so the summed statement here follows from it.
-/

namespace OMA.S_oeis_a237590

/-- A237271(k) via Hoft's characterization: odd divisors d of k with no divisor of k strictly
between d/2 and d. -/
def sigmaParts (k : ℕ) : ℕ :=
  k.divisors.sort.countP fun d =>
    decide (Odd d ∧ ∀ j ∈ k.divisors, j < d → 2 * j ≤ d)

/-- A237590(n): total number of parts after n stages, the sum of A237271(k) for 1 <= k <= n. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, sigmaParts k

/-- Number of 2-dense sublists of divisors of k. -/
def blockCount (k : ℕ) : ℕ :=
  (k.divisors.sort.splitBy (fun d e => decide (e ≤ 2 * d))).length

theorem main : ∀ n : ℕ, 1 ≤ n → a n = ∑ k ∈ Finset.Icc 1 n, blockCount k := by
  sorry

end OMA.S_oeis_a237590
