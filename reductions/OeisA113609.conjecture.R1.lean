import FormalConjectures.OEIS.«113609»

/-!
# Reduction of OeisA113609.conjecture

The two hypotheses separate finding a gap of two between powers from controlling
the prime divisors of the upper base.

Credit: @UCHAkerman
-/

namespace OMA.R_OeisA113609_conjecture_R1

/-- Find a proper power two above a large power of a prime. -/
def H1 : Prop :=
  ∃ p b k l : ℕ, p.Prime ∧ 2 ≤ b ∧ 2 ≤ k ∧ 2 ≤ l ∧
    1000000 ≤ p ^ k ∧ p ^ k + 2 = b ^ l

/-- Exclude upper bases with two distinct prime divisors in these power gaps. -/
def H2 : Prop :=
  ∀ p b k l : ℕ, p.Prime → 2 ≤ b → 2 ≤ k → 2 ≤ l →
    1000000 ≤ p ^ k → p ^ k + 2 = b ^ l → IsPrimePow b

theorem main : H1 → H2 → type_of% @OeisA113609.conjecture := by
  intro hexists hbase
  obtain ⟨p, b, k, l, hp, hb, hk, hl, hlarge, hgap⟩ := hexists
  have hleft : IsPrimePow (p ^ k) := hp.isPrimePow.pow (by omega)
  have hright : IsPrimePow (b ^ l) :=
    (hbase p b k l hp hb hk hl hlarge hgap).pow (by omega)
  refine ⟨p ^ k, hlarge, Or.inr hleft, Or.inr (hgap ▸ hright),
    Nat.Prime.not_prime_pow hk, ?_⟩
  rw [hgap]
  exact Nat.Prime.not_prime_pow hl

end OMA.R_OeisA113609_conjecture_R1
