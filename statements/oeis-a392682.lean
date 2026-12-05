import Mathlib

/-!
# A392682: conjecture that it is the intersection of A006512 and A293457

Source: https://oeis.org/A392682

Credit: @max-otc

Claim: the set of primes p(k) > 3 such that, for every m with 1 < m < k (except m = k - 2 when p(k) > 5), some set of m distinct primes below p(k) has a reciprocal sum whose reduced numerator is divisible by p(k), equals the intersection of A006512 (greater twin primes) and A293457 (primes dividing the numerator of the sum of reciprocals of all smaller primes).
Conventions: k is the number of primes ≤ p, so p = p(k). The numerator is that of the reduced fraction in ℚ.
-/

namespace OMA.S_oeis_a392682

/-- Membership in A392682. -/
def A392682 (p : ℕ) : Prop :=
  p.Prime ∧ 3 < p ∧
    ∀ m : ℕ, 1 < m → m < Nat.primeCounting p → (5 < p → m + 2 ≠ Nat.primeCounting p) →
      ∃ s : Finset ℕ, s.card = m ∧ (∀ q ∈ s, q.Prime ∧ q < p) ∧
        (p : ℤ) ∣ (∑ q ∈ s, (1 : ℚ) / q).num

/-- Membership in A006512: greater of twin primes. -/
def A006512 (p : ℕ) : Prop := p.Prime ∧ (p - 2).Prime

/-- Membership in A293457: primes dividing the numerator of the sum of reciprocals of all smaller primes. -/
def A293457 (p : ℕ) : Prop :=
  p.Prime ∧ (p : ℤ) ∣ (∑ q ∈ (Finset.range p).filter Nat.Prime, (1 : ℚ) / q).num

theorem main : {p : ℕ | A392682 p} = {p : ℕ | A006512 p} ∩ {p : ℕ | A293457 p} := by
  sorry

end OMA.S_oeis_a392682
