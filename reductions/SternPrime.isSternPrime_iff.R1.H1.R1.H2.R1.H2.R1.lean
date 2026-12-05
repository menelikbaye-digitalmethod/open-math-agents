import OMAReductions.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1

/-!
# Reduction SternPrime ... H2.R1: large primes by residue modulo 4

The parent asks that every prime `q ≥ 20000000000000` admit a positive
`b` making `q - 2 b^2` prime and smaller than `q`. Every such `q` is odd,
so the family splits into `q ≡ 1 (mod 4)` (H1) and `q ≡ 3 (mod 4)` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1_H2_R1

/-- Large primes `q ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ q : ℕ, 20000000000000 ≤ q → q.Prime → q % 4 = 1 →
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < q ∧ (q - 2 * b ^ 2).Prime

/-- Large primes `q ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ q : ℕ, 20000000000000 ≤ q → q.Prime → q % 4 = 3 →
    ∃ b : ℕ, 1 ≤ b ∧ 2 * b ^ 2 < q ∧ (q - 2 * b ^ 2).Prime

theorem main : H1 → H2 → OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1.H2 := by
  intro h1 h3 q hq hprime
  have : q % 2 = 1 := (Nat.Prime.eq_two_or_odd hprime).resolve_left (by omega)
  have : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases this with h | h
  · exact h1 q hq hprime h
  · exact h3 q hq hprime h

end OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1_H2_R1
