import Mathlib

/-!
# OEIS A316676

Ordered set of products `(P_s(k) + 1) * (P_s'(k') + 1)` with `s, s' >= 3` and
`k, k' in {3, 4}`, where `P_s(k) = k + (s - 2) * k * (k - 1) / 2` is the `k`-th
`s`-gonal number.

OEIS conjecture:
> Conjecture: All odd numbers d >= 17 excluding d in
> {P_s(k), s >= 3, k >= 5; P_s(k) - 1, s >= 3, k >= 4; a(n)}
> are accurate the primes p = d >= 17.
-/

namespace OMA.S_oeis_a316676

/-- The `k`-th `s`-gonal number `P_s(k) = k * ((s - 2) * k - (s - 4)) / 2`. -/
def polygonal (s k : ℕ) : ℕ :=
  k + (s - 2) * (k * (k - 1) / 2)

/-- The set of terms of OEIS A316676: products `(P_s(k) + 1) * (P_s'(k') + 1)`
with `s, s' >= 3` and `k, k' in {3, 4}`. -/
def A316676Set : Set ℕ :=
  {m | ∃ s s' k k', 3 ≤ s ∧ 3 ≤ s' ∧ (k = 3 ∨ k = 4) ∧ (k' = 3 ∨ k' = 4) ∧
    m = (polygonal s k + 1) * (polygonal s' k' + 1)}

/-- The excluded set `{P_s(k) : s >= 3, k >= 5} ∪ {P_s(k) - 1 : s >= 3, k >= 4} ∪ A316676`. -/
def ExcludedSet : Set ℕ :=
  {d | (∃ s k, 3 ≤ s ∧ 5 ≤ k ∧ d = polygonal s k) ∨
       (∃ s k, 3 ≤ s ∧ 4 ≤ k ∧ d = polygonal s k - 1) ∨
       d ∈ A316676Set}

/-- OEIS A316676 conjecture: an odd integer `d >= 17` lies outside `ExcludedSet`
if and only if `d` is prime. -/
theorem main :
    ∀ d : ℕ, 17 ≤ d → Odd d → (d ∉ ExcludedSet ↔ Nat.Prime d) := by
  sorry

end OMA.S_oeis_a316676
