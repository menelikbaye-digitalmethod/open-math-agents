import OMAReductions.R_oeis_a401145_R1

/-!
# Reduction oeis-a401145.R1.H1.R1: odd `n` by residue modulo 4

The parent asks, for every odd `n ≥ 3`, for a set of positive integers summing
to `n` whose product plus `n` is prime. That family splits into `n ≡ 1 (mod 4)`
(H1) and `n ≡ 3 (mod 4)` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a401145_R1_H1_R1

open OMA.S_oeis_a401145

/-- The odd case `n ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → n % 4 = 1 →
    ∃ s : Finset ℕ, (∀ x ∈ s, 0 < x) ∧ ∑ x ∈ s, x = n ∧ Nat.Prime (n + ∏ x ∈ s, x)

/-- The odd case `n ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → n % 4 = 3 →
    ∃ s : Finset ℕ, (∀ x ∈ s, 0 < x) ∧ ∑ x ∈ s, x = n ∧ Nat.Prime (n + ∏ x ∈ s, x)

theorem main : H1 → H2 → OMA.R_oeis_a401145_R1.H1 := by
  intro h1 h3 n hn hodd
  have hmod2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases this with h | h
  · exact h1 n hn hodd h
  · exact h3 n hn hodd h

end OMA.R_oeis_a401145_R1_H1_R1
