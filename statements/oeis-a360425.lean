import Mathlib

/-!
# OEIS A360425: Indices of records in A018804 (Pillai's function)

Source: https://oeis.org/A360425
Credit: @max-otc

Claim: with a(n) the n-th index (offset 1) at which Pillai's function P(m) = Sum_{k=1..m} gcd(k, m) sets a strict record, a(n) ~ exp(4*(n-1)/21) as n tends to infinity.
Conventions: indices m start at 1, and m is a record index when P(j) < P(m) for all 1 ≤ j < m. The sequence a is the (n-1)-th element (0-based Nat.nth) of this set, and a(n) is evaluated for n ≥ 1.
Not stated here: the other heuristic comments (divisibility patterns, the prime ratio remarks).
-/

namespace OMA.S_oeis_a360425

/-- Pillai's arithmetical function: the sum of gcd(k, n) for k = 1..n. -/
def pillai (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, Nat.gcd k n

/-- `m` is an index of a strict record of Pillai's function. -/
def IsRecord (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ j, 1 ≤ j → j < m → pillai j < pillai m

/-- A360425 with offset 1: the n-th record index. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsRecord (n - 1)

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => Real.exp (4 * ((n : ℝ) - 1) / 21)) := by
  sorry

end OMA.S_oeis_a360425
