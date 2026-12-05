import OMAReductions.R_oeis_a098058_R1

/-!
# Reduction oeis-a098058.R1.H1.R1: odd run lengths by residue modulo 4

The parent asks, for every odd length at least 15, for a run of that many
prime gaps none of which is divisible by 4. That family splits into
`length ≡ 1 (mod 4)` (H1) and `length ≡ 3 (mod 4)` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a098058_R1_H1_R1

/-- Odd run lengths `length ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ length : ℕ, Odd length → 15 ≤ length → length % 4 = 1 →
    ∃ start : ℕ, ∀ i < length, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (start + i)

/-- Odd run lengths `length ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ length : ℕ, Odd length → 15 ≤ length → length % 4 = 3 →
    ∃ start : ℕ, ∀ i < length, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (start + i)

theorem main : H1 → H2 → OMA.R_oeis_a098058_R1.H1 := by
  intro h1 h3 length hodd hlen
  have : length % 2 = 1 := Nat.odd_iff.mp hodd
  have : length % 4 = 1 ∨ length % 4 = 3 := by omega
  rcases this with h | h
  · exact h1 length hodd hlen h
  · exact h3 length hodd hlen h

end OMA.R_oeis_a098058_R1_H1_R1
