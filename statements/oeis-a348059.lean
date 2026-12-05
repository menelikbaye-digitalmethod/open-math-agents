import Mathlib

/-!
# OEIS A348059: a(n) > 0 for all n

Source: https://oeis.org/A348059
Credit: @max-otc

The sequence is a(n) = min {k > n : A235137(k) ≡ -n (mod k)}, or -1 if no such k exists. Here A235137(k) = Sum_{i=1..k} i^phi(k).
Conjecture: a(n) > 0 for all n, i.e. such a k always exists.
Conventions: offset 1, so n ≥ 1. The congruence A235137(k) ≡ -n (mod k) is encoded as k ∣ A235137(k) + n.
-/

namespace OMA.S_oeis_a348059

/-- A235137(k) = sum over i = 1..k of i^phi(k). -/
def A235137 (k : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 k, i ^ Nat.totient k

open Classical in
/-- A348059: least k > n with k dividing A235137(k) + n, or -1 if none exists. -/
noncomputable def a (n : ℕ) : ℤ :=
  if h : ∃ k, n < k ∧ k ∣ A235137 k + n then (Nat.find h : ℤ) else -1

/-- Conjecture: a(n) > 0 for all n ≥ 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a348059
