import OMAReductions.R_oeis_a083338_R1

/-!
# Reduction oeis-a083338.R1.H1.R1: residue-class split of even Goldbach targets

The parent asks that every even integer `n ≥ 4` is a sum of two primes. Even
targets split into the two arithmetic progressions `n ≡ 0 (mod 4)` (H1) and
`n ≡ 2 (mod 4)` (H2), which have different admissible residue patterns for the
summands (two primes congruent to `1` and `3` modulo `4`, versus two primes in
the same class modulo `4`, or a representation using the prime `2`).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a083338_R1_H1_R1

/-- Even Goldbach targets with `n ≡ 0 (mod 4)`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → n % 4 = 0 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

/-- Even Goldbach targets with `n ≡ 2 (mod 4)`. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → n % 4 = 2 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

theorem main : H1 → H2 → OMA.R_oeis_a083338_R1.H1 := by
  intro h0 h2 n hn hn4
  have : n % 4 = 0 ∨ n % 4 = 2 := by
    have : n % 2 = 0 := Nat.even_iff.mp hn
    omega
  rcases this with h | h
  · exact h0 n hn hn4 h
  · exact h2 n hn hn4 h

end OMA.R_oeis_a083338_R1_H1_R1
