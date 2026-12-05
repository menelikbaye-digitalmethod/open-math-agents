import OMAStatements.S_oeis_a087713

/-!
# Reduction of A087713 (record values are odd primes)

For a prime `p`, `(p - 1)(p + 1) ≥ 3`, so `termAtPrime p`, the largest prime factor, is a
prime. The value `2` is never a record: `termAtPrime 2 = 3`, so a prime `p ≥ 3` with value
`2` has the smaller prime `2` with a larger value, and `p = 2` has value `3`. So every record
value `q` is an odd prime. What is left is that a record value has `2q - 1` or `2q + 1` prime
(`H1`), and the converse direction (`H2`).
-/

namespace OMA.R_oeis_a087713_R1

open OMA.S_oeis_a087713

/-- A record value `q` (an odd prime) has `2q - 1` or `2q + 1` prime. -/
def H1 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → q ≠ 2 → termAtPrime p = q →
    (∀ r < p, r.Prime → termAtPrime r < q) → (2 * q - 1).Prime ∨ (2 * q + 1).Prime

/-- An odd prime `q` with `2q - 1` or `2q + 1` prime is a record value. -/
def H2 : Prop := ∀ q : ℕ, q ≠ 2 → q.Prime → ((2 * q - 1).Prime ∨ (2 * q + 1).Prime) →
    ∃ p : ℕ, p.Prime ∧ termAtPrime p = q ∧ ∀ r < p, r.Prime → termAtPrime r < q

theorem term_prime (p : ℕ) (hp : p.Prime) : (termAtPrime p).Prime := by
  have h2 := hp.two_le
  have h1 : 1 < (p - 1) * (p + 1) := by
    have : 1 ≤ p - 1 := by omega
    nlinarith
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup _ (Nat.nonempty_primeFactors.mpr h1) id
  unfold termAtPrime
  rw [he]
  exact Nat.prime_of_mem_primeFactors hi

theorem term_two : termAtPrime 2 = 3 := by
  simp [termAtPrime, Nat.prime_three.primeFactors]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087713.main := by
  intro h1 h2 q
  constructor
  · rintro ⟨p, hp, hq, hrec⟩
    have hqp : q.Prime := hq ▸ term_prime p hp
    have hq2 : q ≠ 2 := by
      rintro rfl
      by_cases hp2 : p = 2
      · subst hp2; rw [term_two] at hq; omega
      · have := hrec 2 (by have := hp.two_le; omega) Nat.prime_two
        rw [term_two] at this; omega
    exact ⟨hq2, hqp, h1 p q hp hqp hq2 hq hrec⟩
  · rintro ⟨hq2, hqp, h⟩
    exact h2 q hq2 hqp h

end OMA.R_oeis_a087713_R1
