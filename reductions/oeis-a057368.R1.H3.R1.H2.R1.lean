import OMAReductions.R_oeis_a057368_R1_H3_R1

/-!
# Reduction oeis-a057368.R1.H3.R1.H2.R1: residue split of large primes `n ≡ 1 (mod 4)`

The parent asks that every prime `n > 5000` with `n ≡ 1 (mod 4)` has some
`1 ≤ b ≤ n` for which `n^2 + b^2` is prime. Those primes fall into the two
classes `n ≡ 1 (mod 8)` (H1) and `n ≡ 5 (mod 8)` (H2), which are the two
lifts of `1 (mod 4)` and have different admissible residue patterns for `b`.
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a057368_R1_H3_R1_H2_R1

/-- Large primes with `n ≡ 1 (mod 8)`. -/
def H1 : Prop :=
  ∀ n : ℕ, n.Prime → n % 8 = 1 → 5000 < n →
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime

/-- Large primes with `n ≡ 5 (mod 8)`. -/
def H2 : Prop :=
  ∀ n : ℕ, n.Prime → n % 8 = 5 → 5000 < n →
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a057368_R1_H3_R1.H2 := by
  intro h1 h5 n hp hn1 hgt
  have : n % 8 = 1 ∨ n % 8 = 5 := by omega
  rcases this with h | h
  · exact h1 n hp h hgt
  · exact h5 n hp h hgt

end OMA.R_oeis_a057368_R1_H3_R1_H2_R1
