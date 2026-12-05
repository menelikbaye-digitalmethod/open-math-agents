import Mathlib

/-!
# OEIS A247233: 2683 does not occur in A075323 (a(388) = 0)

Source: https://oeis.org/A247233

Credit: @max-otc

Claim: the odd prime 2683 (the 388th odd prime) never occurs in A075323, so a(388) = 0.
Conventions: A075323 has offset 1. Pair n (n ≥ 1) is (p, p+2n), where p is the least odd prime
not used earlier such that p+2n is prime and not used earlier. A075323 lists the pairs in order,
so A(2n-1) = p and A(2n) = p+2n. The pair step is formalised with `sInf`, which is the
intended value whenever such a p exists.
Not stated here: the remark that A075323(a(n)) = A065091(n) whenever a(n) > 0.
-/

namespace OMA.S_oeis_a247233

/-- Least odd prime `p` not in `S` with `p + 2n` prime and not in `S`. -/
noncomputable def lo (n : ℕ) (S : Finset ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ p ≠ 2 ∧ p ∉ S ∧ (p + 2 * n).Prime ∧ (p + 2 * n) ∉ S}

/-- The set of primes used after the first `k` pairs. -/
noncomputable def used : ℕ → Finset ℕ
  | 0 => ∅
  | k + 1 => used k ∪ {lo (k + 1) (used k), lo (k + 1) (used k) + 2 * (k + 1)}

/-- A075323 (offset 1): the pairs (p, p+2n) listed in order. -/
noncomputable def A (m : ℕ) : ℕ :=
  let k := (m - 1) / 2
  let p := lo (k + 1) (used k)
  if m % 2 = 1 then p else p + 2 * (k + 1)

theorem main : ∀ m : ℕ, 1 ≤ m → A m ≠ 2683 := by
  sorry

end OMA.S_oeis_a247233
