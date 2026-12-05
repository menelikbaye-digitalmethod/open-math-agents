import Mathlib

/-!
# OEIS A331784: ratio A331912(n)/A331784(n) tends to 1

Source: https://oeis.org/A331784
Credit: @max-otc

Conjecture: A331912(n) / a(n) -> 1 as n -> infinity, where a = A331784 (at most one prime index
already in the sequence, counted with multiplicity) and A331912 (at most one distinct prime index
already in the sequence). Both have offset 1.
Conventions: the prime index of a prime p is Nat.primeCounting p. Each sequence is increasing and
greedy, so a number k is a term iff k = 1 or its count of prime indices already in the sequence
(counting multiplicity for A331784, distinct for A331912) is at most 1. Membership of k depends
only on smaller numbers, so it is computed by recursion on the set of terms below.
-/

namespace OMA.S_oeis_a331784

/-- Number of prime indices of k (with multiplicity) lying in S. -/
def cnt1 (k : ℕ) (S : Finset ℕ) : ℕ :=
  ((k.primeFactorsList.map Nat.primeCounting).filter (fun m => m ∈ S)).length

/-- Number of distinct prime indices of k lying in S. -/
def cnt2 (k : ℕ) (S : Finset ℕ) : ℕ :=
  ((k.primeFactors.image Nat.primeCounting).filter (fun m => m ∈ S)).card

/-- Set of terms that are at most N, built greedily using the count function c. -/
def build (c : ℕ → Finset ℕ → ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | k + 1 => if c (k + 1) (build c k) ≤ 1 then insert (k + 1) (build c k) else build c k

/-- Predicate: k is a term of A331784. -/
def P1 (k : ℕ) : Prop := 0 < k ∧ k ∈ build cnt1 k

/-- Predicate: k is a term of A331912. -/
def P2 (k : ℕ) : Prop := 0 < k ∧ k ∈ build cnt2 k

/-- A331784, offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P1 (n - 1)

/-- A331912, offset 1. -/
noncomputable def b (n : ℕ) : ℕ := Nat.nth P2 (n - 1)

theorem main : Filter.Tendsto (fun n : ℕ => (b n : ℝ) / (a n : ℝ)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a331784
