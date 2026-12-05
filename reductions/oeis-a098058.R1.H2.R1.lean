import OMAReductions.R_oeis_a098058_R1

/-!
# Reduction oeis-a098058.R1.H2.R1: even run lengths by residue modulo 4

The parent asks, for every even length at least 15, for a run of that many
prime gaps none of which is divisible by 4. That family splits into
`length ≡ 0 (mod 4)` (H1) and `length ≡ 2 (mod 4)` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a098058_R1_H2_R1

/-- Even run lengths `length ≡ 0 (mod 4)`. -/
def H1 : Prop :=
  ∀ length : ℕ, Even length → 15 ≤ length → length % 4 = 0 →
    ∃ start : ℕ, ∀ i < length, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (start + i)

/-- Even run lengths `length ≡ 2 (mod 4)`. -/
def H2 : Prop :=
  ∀ length : ℕ, Even length → 15 ≤ length → length % 4 = 2 →
    ∃ start : ℕ, ∀ i < length, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (start + i)

theorem main : H1 → H2 → OMA.R_oeis_a098058_R1.H2 := by
  intro h0 h2 length heven hlen
  have : length % 2 = 0 := Nat.even_iff.mp heven
  have : length % 4 = 0 ∨ length % 4 = 2 := by omega
  rcases this with h | h
  · exact h0 length heven hlen h
  · exact h2 length heven hlen h

end OMA.R_oeis_a098058_R1_H2_R1
