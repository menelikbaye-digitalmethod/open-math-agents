import Mathlib

/-!
# OEIS A379240: restricted growth transform of [n', gcd(n, n')] on A048103, and of n elsewhere

Source: https://oeis.org/A379240
Credit: Sudharsan Rajendiran

A379240 is the lexicographically earliest infinite sequence such that `a(i) = a(j) => f(i) = f(j)`
for all `i, j`, where `f(n) = [A003415(n), A085731(n)]` if A359550(n) = 1 and `f(n) = n` otherwise.
Here A003415(n) = `n'` is the arithmetic derivative, A085731(n) = `gcd(n, n')`, and A359550 is
the characteristic function of A048103 (numbers not divisible by `p^p` for any prime `p`).
The entry conjectures that A379240 is also the lexicographically earliest infinite sequence such
that `a(i) = a(j) => A003415(i) = A003415(j), A085731(i) = A085731(j) and A376418(i) = A376418(j)`
for all `i, j ≥ 1`, i.e. the restricted growth sequence transform of the triple
`[A003415(n), A085731(n), A376418(n)]`, where A376418(n) = `n - A276086(A276085(n))`, with A276085
and A276086 the primorial base log and exp functions.

Conventions: the lexicographically earliest infinite sequence with `a(i) = a(j) => h(i) = h(j)`
is the restricted growth sequence transform of `h`, which satisfies `a(i) = a(j) <=> h(i) = h(j)`;
two such transforms coincide iff the equivalence relations `h(i) = h(j)` coincide on `n ≥ 1`.
So the conjecture is stated as: for all `i, j ≥ 1`, `f(i) = f(j)` iff the triples at `i` and `j`
agree. Since `f(n)` is a pair for `n` in A048103 and the number `n` otherwise, `f(i) = f(j)`
means: both in A048103 with equal `n'` and `gcd(n, n')`, or neither in A048103 and `i = j`.
The arithmetic derivative is `n' = Sum_{p | n} v_p(n) * (n / p)`. With `p_k` the `k`-th prime
(0-indexed, `p_0 = 2`) and `P(k) = p_0 * ... * p_(k-1)` (`P(0) = 1`): A276085 is the fully
additive function with A276085(p_k) = `P(k)`, and A276086(n) = `Product_k p_k^(d_k)` where `d_k`
is the `k`-th digit of `n` in the primorial base, `d_k = floor(n / P(k)) mod p_k`.
-/

namespace OMA.S_oeis_a379240

/-- The arithmetic derivative A003415. -/
def deriv (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- A085731(n) = `gcd(n, n')`. -/
def A085731 (n : ℕ) : ℕ := Nat.gcd n (deriv n)

/-- Membership in A048103 (A359550(n) = 1): no prime `p` has `p^p ∣ n`. -/
def InA048103 (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, n.factorization p < p

/-- The `k`-th prime, 0-indexed. -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime k

/-- The primorial `P(k)` of the first `k` primes. -/
noncomputable def P (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, pr i

/-- A276085: the primorial base log, fully additive with `p_k ↦ P(k)`. -/
noncomputable def A276085 (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * P (Nat.count Nat.Prime p)

/-- A276086: the primorial base exp, `Product_k p_k^(k-th primorial base digit of n)`. -/
noncomputable def A276086 (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.range (n + 1), pr k ^ ((n / P k) % pr k)

/-- A376418(n) = `n - A276086(A276085(n))`. -/
noncomputable def A376418 (n : ℕ) : ℕ := n - A276086 (A276085 n)

/-- `f(i) = f(j)` for the function `f` defining A379240. -/
def FEq (i j : ℕ) : Prop :=
  (InA048103 i ∧ InA048103 j ∧ deriv i = deriv j ∧ A085731 i = A085731 j) ∨
    (¬ InA048103 i ∧ ¬ InA048103 j ∧ i = j)

/-- The conjecture: the restricted growth transforms of `f` and of the triple
`[A003415, A085731, A376418]` coincide, i.e. they induce the same equivalence on `n ≥ 1`. -/
theorem main :
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      (FEq i j ↔
        (deriv i = deriv j ∧ A085731 i = A085731 j ∧ A376418 i = A376418 j)) := by
  sorry

end OMA.S_oeis_a379240
