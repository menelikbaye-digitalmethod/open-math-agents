import OMAReductions.R_oeis_a387421_R1

/-!
# Reduction oeis-a387421.R1.H1.R1: Euler exponent split

The parent bounds the number of primes in the square cofactor that contribute the
Euler prime, for an odd perfect number in Euler form `q^a m^2` with `q ≡ a ≡ 1 (mod 4)`.
The congruence `a ≡ 1 (mod 4)` leaves two families: the special exponent `a = 1` (H1)
and the exponents `a ≥ 5` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a387421_R1_H1_R1

open ArithmeticFunction

/-- Euler form with special exponent `1`. -/
def H1 : Prop :=
  ∀ q m : ℕ, q.Prime → q % 4 = 1 → q.Coprime m →
    Odd (q * m ^ 2) → (q * m ^ 2).Perfect →
    (m.primeFactors.filter (fun p ↦ q ∣ sigma 1 (p ^ (2 * m.factorization p)))).card ≤ 1

/-- Euler form with special exponent `a ≥ 5`, `a ≡ 1 (mod 4)`. -/
def H2 : Prop :=
  ∀ q a m : ℕ, q.Prime → q % 4 = 1 → 5 ≤ a → a % 4 = 1 → q.Coprime m →
    Odd (q ^ a * m ^ 2) → (q ^ a * m ^ 2).Perfect →
    (m.primeFactors.filter (fun p ↦ q ∣ sigma 1 (p ^ (2 * m.factorization p)))).card ≤ 1

theorem main : H1 → H2 → OMA.R_oeis_a387421_R1.H1 := by
  intro h1 h2 q a m hq hq4 ha4 hcop hodd hperf
  have : a = 1 ∨ 5 ≤ a := by omega
  rcases this with ha1 | hge5
  · subst ha1
    rw [pow_one] at hodd hperf
    exact h1 q m hq hq4 hcop hodd hperf
  · exact h2 q a m hq hq4 hge5 ha4 hcop hodd hperf

end OMA.R_oeis_a387421_R1_H1_R1
