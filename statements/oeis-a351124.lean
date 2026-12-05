import Mathlib

/-!
# A351124: least k with prime(n), ..., prime(n+k-1) splittable into two equal-sum sets

Source: https://oeis.org/A351124
-- Credit: @julianibarz

Statement:
a(n) is the least k > 0 such that the set { prime(n), ..., prime(n+k-1) } can be
partitioned into two disjoint sets with equal sum, or -1 if no such k exists
(prime(n) denotes the n-th prime number).
Conjecture: all terms are positive.

Conventions:
- Offset 1: prime(1) = 2, encoded as `Nat.nth Nat.Prime (n - 1)`; the conjecture is
  claimed for every n ≥ 1.
- The set { prime(n), ..., prime(n+k-1) } is the image of `Finset.Ico n (n + k)`
  under `prime`.
- A partition into two disjoint sets with equal sum is a subset P of the set S with
  the sum of P equal to the sum of S minus P (the two parts are P and S minus P).
  Empty parts are allowed by this encoding, but they never matter: the primes are
  positive, so an empty part would force the whole sum to be 0, impossible for k > 0.
- `a n` is valued in ℤ, equal to the least such k when one exists and -1 otherwise,
  following the OEIS definition; the conjecture says `0 < a n` for all n ≥ 1, i.e.
  some such k always exists.
-/

namespace OMA.S_oeis_a351124

/-- The n-th prime, 1-indexed: `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The set { prime(n), ..., prime(n+k-1) }. -/
noncomputable def window (n k : ℕ) : Finset ℕ :=
  (Finset.Ico n (n + k)).image prime

/-- `s` can be partitioned into two disjoint sets `P` and `s \ P` with equal sum. -/
def Balanced (s : Finset ℕ) : Prop :=
  ∃ P ⊆ s, ∑ p ∈ P, p = ∑ p ∈ s \ P, p

instance (s : Finset ℕ) : Decidable (Balanced s) := by
  unfold Balanced; infer_instance

open Classical in
/-- A351124: the least k > 0 with `window n k` balanced, or -1 if there is none. -/
noncomputable def a (n : ℕ) : ℤ :=
  if h : ∃ k, 0 < k ∧ Balanced (window n k) then (Nat.find h : ℤ) else -1

theorem main : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a351124
