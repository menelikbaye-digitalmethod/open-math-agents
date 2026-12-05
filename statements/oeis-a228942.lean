import Mathlib

/-!
# A228942: Number of decompositions of highly composite numbers (A002182)
into unordered sums of two highly abundant numbers (A002093).

Source: https://oeis.org/A228942

Formalizes the conjecture recorded in OEIS A228942 (2013): "this sequence is
always positive, analogous to sequence A045917 for the strong Goldbach
conjecture."

The source is slightly ambiguous. The sequence has offset 1 and official data
`0, 1, 2, 2, 3, 4, ...`, so a(1) = 0: the first highly composite number is 1,
which is not a sum of two positive highly abundant numbers. The literal reading
`∀ n, 0 < a n` is therefore already false from the entry's own terms. The
standard reading, and the one indicated by the Goldbach analogy (every even
integer ≥ 4 is a sum of two primes; A045917 counts such decompositions of 2n
and vanishes only at n = 1), is that every later term is positive: every
highly composite number greater than 1 is an unordered sum of two highly
abundant numbers. That is the claim formalized below.

Conventions:
* A002182(n) is the n-th highly composite number (a positive integer with
  more divisors than every smaller positive integer), `Nat.nth HC (n - 1)`
  (helper `H`).
* A002093: a positive integer is highly abundant when its sum of divisors is
  strictly larger than that of every smaller positive integer (helper `HA`).
* a(n) is the number of unordered decompositions A002182(n) = x + y with
  x, y highly abundant and x ≤ y, counted as `Nat.card` of those `x` with `2 * x ≤ H n`.
-/

namespace OMA.S_oeis_a228942

/-- `m` is highly composite: it has more divisors than every smaller positive integer. -/
def HC (m : ℕ) : Prop :=
  0 < m ∧ ∀ k ∈ Finset.Icc 1 (m - 1), k.divisors.card < m.divisors.card

/-- `m` is highly abundant: its sum of divisors exceeds that of every smaller positive integer. -/
def HA (m : ℕ) : Prop :=
  0 < m ∧ ∀ k ∈ Finset.Icc 1 (m - 1), (∑ d ∈ k.divisors, d) < ∑ d ∈ m.divisors, d

/-- A002182(n), the n-th highly composite number. -/
noncomputable def H (n : ℕ) : ℕ := Nat.nth HC (n - 1)

/-- The number of unordered decompositions of A002182(n) into a sum of two highly abundant numbers. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {x : ℕ | HA x ∧ 2 * x ≤ H n ∧ HA (H n - x)}

/-- The conjecture recorded in A228942, on the standard reading explained above. -/
theorem main : ∀ n : ℕ, 1 < n → 0 < a n := by
  sorry

end OMA.S_oeis_a228942
