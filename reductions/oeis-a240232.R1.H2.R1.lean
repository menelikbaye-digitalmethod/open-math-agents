import OMAReductions.R_oeis_a240232_R1

/-!
# Reduction oeis-a240232.R1.H2.R1: large primes by residue modulo 4

The parent asks that every prime `p > 300` admit a positive `a` making both
`p + a` and `p + a^2` prime. Every such `p` is odd, so the family splits into
`p ≡ 1 (mod 4)` (H1) and `p ≡ 3 (mod 4)` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a240232_R1_H2_R1

/-- The statement for primes `p > 300` with `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ p : ℕ, 300 < p → Nat.Prime p → p % 4 = 1 →
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

/-- The statement for primes `p > 300` with `p ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ p : ℕ, 300 < p → Nat.Prime p → p % 4 = 3 →
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a240232_R1.H2 := by
  intro h1 h3 p hp hprime
  have : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hprime).resolve_left (by omega)
  have : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases this with h | h
  · exact h1 p hp hprime h
  · exact h3 p hp hprime h

end OMA.R_oeis_a240232_R1_H2_R1
