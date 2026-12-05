import Mathlib

/-!
# A367063: least k admitting an n-subset u of {1..k} with Sum u(i) * prime(u(i)) divisible by Sum u(i)

Source: https://oeis.org/A367063
-- Credit: @julianibarz

Statement:
Conjecture (Robert Israel, Jun 07 2026): a(n) <= n + 3 for all n.

Here a(n) is the least number k such that there exists a subset u of n distinct
elements of {1..k} for which Sum_{i = 1..n} u(i) * prime(u(i)) mod Sum_{i = 1..n} u(i) = 0.

Conventions:
- Offset 1: the sequence starts at a(1) = 1, so the conjecture is claimed for n >= 1.
- prime(j) is the j-th prime with prime(1) = 2, i.e. Nat.nth Nat.Prime (j - 1).
- A subset u of n distinct elements of {1..k} is a Finset u of ℕ with u ⊆ Icc 1 k and
  card u = n; the condition is that (Sum over j in u of j * prime j) mod (Sum over j in u
  of j) equals 0.
- a(n) is defined as sInf of the set of admissible k. Since sInf of the empty set is 0 in ℕ,
  the theorem also asserts that some admissible k exists, so the bound is not vacuous.
-/

namespace OMA.S_oeis_a367063

/-- The j-th prime, 1-indexed: prime 1 = 2, prime 2 = 3, ... -/
noncomputable def prime (j : ℕ) : ℕ := Nat.nth Nat.Prime (j - 1)

/-- There is a subset u of n distinct elements of {1..k} with
Sum u(i) * prime(u(i)) mod Sum u(i) = 0. -/
def HasGoodSubset (n k : ℕ) : Prop :=
  ∃ u : Finset ℕ, u ⊆ Finset.Icc 1 k ∧ u.card = n ∧
    (∑ j ∈ u, j * prime j) % (∑ j ∈ u, j) = 0

/-- A367063: the least k such that HasGoodSubset n k. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | HasGoodSubset n k}

theorem main : ∀ n : ℕ, 1 ≤ n → (∃ k, HasGoodSubset n k) ∧ a n ≤ n + 3 := by
  sorry

end OMA.S_oeis_a367063
