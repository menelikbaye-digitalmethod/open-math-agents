import OMAReductions.R_oeis_a282410_R1

/-!
# Reduction oeis-a282410.R1.H2.R1: primes p > 1000 with p ≡ 1 (mod 4)
vs p ≡ 3 (mod 4)

The parent is McIntosh's congruence `C(2p-1, p-1) ≢ 1 (mod p^5)` for every
prime `p > 1000`. Every such prime is odd, so the family splits into the two
nonzero residue classes modulo 4.
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a282410_R1_H2_R1

/-- Primes `p > 1000` with `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 < p → p % 4 = 1 → Nat.choose (2 * p - 1) (p - 1) % p ^ 5 ≠ 1

/-- Primes `p > 1000` with `p ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 < p → p % 4 = 3 → Nat.choose (2 * p - 1) (p - 1) % p ^ 5 ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a282410_R1.H2 := by
  intro h1 h3 p hp hp1000
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left hp2
  have : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases this with h | h
  · exact h1 p hp hp1000 h
  · exact h3 p hp hp1000 h

end OMA.R_oeis_a282410_R1_H2_R1
