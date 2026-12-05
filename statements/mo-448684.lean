import Mathlib

/-!
# Goldbach conjecture and the difference of two primes

Source: https://mathoverflow.net/questions/448684
Credit: @pankajarm

What is stated: the question asks whether, when an even number 2n is a sum of two primes, the
primes p, q with 2n = p + q can be chosen so that the difference p - q is bounded in terms of n,
and records that the difference is not bounded by a constant. `main` is exactly that recorded
fact: for every constant C there is an n such that 2n is a sum of two primes
(first conjunct) and EVERY representation 2n = p + q with p, q prime has |p - q| > C
(second conjunct). So no choice of the two primes keeps the difference below a fixed constant.
Reading choices: p, q, n, C are natural numbers; the difference is the absolute value of p - q
computed in the integers (so the order of p and q does not matter and there is no truncated
subtraction); the representation ranges over all pairs of primes, including p = q.
Asks left out: the main, open-ended ask (which bound in terms of n is known, i.e. a reference for
an upper bound on the smallest difference as a function of n) is not covered; only the negative
part (no constant bound) is stated.
How it is settled: proved in the proof file, following the hint in the question: (C+2)! + k is
composite for 2 <= k <= C + 2, so there are consecutive odd primes p < q with q - p > C; for
2n = p + q every representation has one prime <= p and the other >= q.
-/

namespace OMA.S_mo_448684

theorem main : ∀ C : ℕ, ∃ n : ℕ,
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n) ∧
    ∀ p q : ℕ, p.Prime → q.Prime → p + q = 2 * n → (C : ℤ) < |(p : ℤ) - (q : ℤ)| := by sorry

end OMA.S_mo_448684
