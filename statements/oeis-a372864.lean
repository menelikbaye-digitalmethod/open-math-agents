import Mathlib

/-!
# OEIS A372864: numbers k such that A372720(k) = 0

Source: https://oeis.org/A372864
Credit: Sudharsan Rajendiran

A372720(n) = tau(n) - A008479(n), where tau(n) is the number of divisors of n and A008479(n) is
the number of m <= n with the same set of prime factors as n. A372864 lists the k with
A372720(k) = 0. The entry conjectures that A372864 is a proper subset of A361098, the numbers k that
are neither prime powers nor squarefree with rad(k) * A053669(k) < k and k / rad(k) >= A119288(k)
(A053669(k) is the smallest prime not dividing k, A119288(k) the second smallest prime factor of k).

Conventions: the first term a(1) = 1 is not in A361098 (it is squarefree; the entry itself treats it
separately), so the inclusion is stated for k > 1. Properness is stated as the existence of a term
of A361098 with A372720 nonzero. For k that is not a prime power and k > 1, the second smallest
prime factor is the least prime factor of k exceeding the least prime factor `Nat.minFac k`.
-/

namespace OMA.S_oeis_a372864

/-- The radical of `n`: the product of its distinct prime factors (A007947). -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- A008479(n): the number of `m ≤ n` (with `m ≥ 1`) having the same prime factors as `n`. -/
def f (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun m => m.primeFactors = n.primeFactors)).card

/-- A372720(n) = tau(n) - A008479(n). -/
def g (n : ℕ) : ℤ := (n.divisors.card : ℤ) - (f n : ℤ)

/-- A053669(n): the smallest prime not dividing `n`. -/
noncomputable def spnd (n : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ ¬ p ∣ n}

/-- The second smallest prime factor of `n` (A119288, for `n` not a prime power). -/
noncomputable def secondPF (n : ℕ) : ℕ := sInf {q : ℕ | q.Prime ∧ q ∣ n ∧ n.minFac < q}

/-- Membership in A361098 = A360765 ∩ A360768. -/
def InA361098 (k : ℕ) : Prop :=
  ¬ IsPrimePow k ∧ ¬ Squarefree k ∧ rad k * spnd k < k ∧ secondPF k ≤ k / rad k

theorem main :
    (∀ k : ℕ, 1 < k → g k = 0 → InA361098 k) ∧ (∃ k : ℕ, InA361098 k ∧ g k ≠ 0) := by
  sorry

end OMA.S_oeis_a372864
