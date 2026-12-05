import Mathlib

/-!
# OEIS A391938: numbers k not divisible by p^p with A373842(k) >= k

Source: https://oeis.org/A391938
Credit: Sudharsan Rajendiran

A391938 lists the numbers `k` not divisible by `p^p` for any prime `p` (A048103) for which
A373842(k) >= k, where A373842(k) = A003415(A276085(k)) is the arithmetic derivative of the
primorial base log-function. The entry conjectures that, after the initial term 5, the sequence is
the intersection of A048103 with the complement of A373847 (the numbers `k` with
A373842(k) <= k). In other words, for every `k ≠ 5`: `k` is a term if and only if `k` is in
A048103 and A373842(k) > k. (The entry adds the alternative description as the complement of
A100716 ∪ A373848; that form also contains `k = 1`, where A373842(1) = 0, so we state only the
first form.) Equivalently, 5 is the only fixed point of A373842 in A048103; compare the
conjecture in A373848 that 5 is the only fixed point of A373842 at all.

Conventions: A276085 is fully additive with A276085(p) = p#/p, the product of the primes `< p`,
which is `primorial (p - 1)`; so A276085(k) = Sum over primes `p | k` of `v_p(k) * primorial (p - 1)`.
The arithmetic derivative is A003415(n) = Sum over primes `p | n` of `v_p(n) * (n / p)` (so
A003415(0) = A003415(1) = 0 and A003415(p) = 1). We work with positive `k`.
-/

namespace OMA.S_oeis_a391938

/-- A003415: the arithmetic derivative. -/
def arithDeriv (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- A276085: the primorial base log-function. -/
def primorialLog (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p * primorial (p - 1)

/-- A373842(k) = A003415(A276085(k)). -/
def A373842 (k : ℕ) : ℕ := arithDeriv (primorialLog k)

/-- A048103: `k` is not divisible by `p^p` for any prime `p`. -/
def NoPP (k : ℕ) : Prop := ∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k

/-- `k` is a term of A391938. -/
def IsTerm (k : ℕ) : Prop := NoPP k ∧ k ≤ A373842 k

theorem main : ∀ k : ℕ, 1 ≤ k → k ≠ 5 → (IsTerm k ↔ NoPP k ∧ k < A373842 k) := by
  sorry

end OMA.S_oeis_a391938
