import Mathlib

/-!
# OEIS A260576: least k such that the product of the first n primes of the form m^2+1 divides k^2+1

Source: https://oeis.org/A260576
Credit: Sudharsan Rajendiran

A260576(n) (offset 1) is the least k such that the product of the first n primes of the form
`m^2 + 1` (A002496: 2, 5, 17, 37, 101, ...) divides `k^2 + 1`; data 1, 3, 13, 327, 36673, ...
Michel Lagneau conjectured (Jul 2015) that the sequence is infinite, i.e. that every term exists.
Robert Israel (Jun 2025) observed that this follows from the Chinese Remainder Theorem: for any
finite set of primes `p(i) = m(i)^2 + 1` one may take `k ≡ m(i) (mod p(i))` for all `i`.

Formalization conventions: `IsP p` says that `p` is a prime of the form `m^2 + 1`, the `i`-th such
prime (0-indexed) is `Nat.nth IsP i`, and `b n` is the product of the first `n` of them. The term
`a n` is `sInf {k | b n ∣ k ^ 2 + 1}`, so the claim that `a n` exists is stated as
`b n ∣ a n ^ 2 + 1` (if the set were empty, `sInf` would be `0` and this would fail, as `b n ≥ 2`
for `n ≥ 1`). Whether there are infinitely many primes of the form `m^2 + 1` is Landau's open
problem, so the statement is made for every `n` for which the first `n` such primes exist, i.e.
under the hypothesis `∀ i < n, IsP (Nat.nth IsP i)`; this is exactly the conjecture that every
term of the sequence is defined. (For `n = 0` the claim is trivial.)
-/

namespace OMA.S_oeis_a260576

/-- `p` is a prime of the form `m^2 + 1` (the terms of A002496). -/
abbrev IsP (p : ℕ) : Prop := p.Prime ∧ ∃ m : ℕ, p = m ^ 2 + 1

/-- The product of the first `n` primes of the form `m^2 + 1`. -/
noncomputable def b (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth IsP i

/-- A260576(n): the least `k` such that `b n` divides `k^2 + 1`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | b n ∣ k ^ 2 + 1}

theorem main : ∀ n : ℕ, (∀ i < n, IsP (Nat.nth IsP i)) → b n ∣ a n ^ 2 + 1 := by
  sorry

end OMA.S_oeis_a260576
