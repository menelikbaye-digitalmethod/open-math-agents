import OMAReductions.R_BealConjecture_beal_conjecture_R3
import Mathlib
/-!
# Beal, step `BealConjecture.beal_conjecture.R3.H2`: `a^4 + b^4 = c^r` modulo `16`, `5` and `13`
For coprime `a, b`, the sum `a^4 + b^4` lies in `{1, 2}` modulo `16` and modulo `5`, and avoids
`{0, 7, 8, 11}` modulo `13` (fourth powers are `{0, 1}` mod `16` and mod `5`, `{0, 1, 3, 9}` mod `13`).
* `H1`: `c ≡ 9 (mod 16)`: for odd `r`, `c^r ≡ 9 (mod 16)`.
* `H2`: `c^r ≡ 0, 3, 4 (mod 5)`.
* `H3`: `c^r ≡ 0, 7, 8, 11 (mod 13)`.
* `H4`: the remaining cases (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_BealConjecture_beal_conjecture_R3_H2_R1

/-- `c ≡ 9 (mod 16)`, excluded modulo `16`. -/
def H1 : Prop := ∀ a b c r : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → r.Prime → Odd r →
    (∀ q : ℕ, q.Prime → q ∣ c → 8 ∣ q - 1) → c % 16 = 9 → a ^ 4 + b ^ 4 ≠ c ^ r

/-- `c^r ≡ 0, 3, 4 (mod 5)`, excluded modulo `5`. -/
def H2 : Prop := ∀ a b c r : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → r.Prime → Odd r →
    (∀ q : ℕ, q.Prime → q ∣ c → 8 ∣ q - 1) →
    (c ^ r % 5 = 0 ∨ c ^ r % 5 = 3 ∨ c ^ r % 5 = 4) → a ^ 4 + b ^ 4 ≠ c ^ r

/-- `c^r ≡ 0, 7, 8, 11 (mod 13)`, excluded modulo `13`. -/
def H3 : Prop := ∀ a b c r : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → r.Prime → Odd r →
    (∀ q : ℕ, q.Prime → q ∣ c → 8 ∣ q - 1) →
    (c ^ r % 13 = 0 ∨ c ^ r % 13 = 7 ∨ c ^ r % 13 = 8 ∨ c ^ r % 13 = 11) → a ^ 4 + b ^ 4 ≠ c ^ r

/-- The remaining cases. -/
def H4 : Prop := ∀ a b c r : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → r.Prime → Odd r →
    (∀ q : ℕ, q.Prime → q ∣ c → 8 ∣ q - 1) → c % 16 ≠ 9 →
    ¬ (c ^ r % 5 = 0 ∨ c ^ r % 5 = 3 ∨ c ^ r % 5 = 4) →
    ¬ (c ^ r % 13 = 0 ∨ c ^ r % 13 = 7 ∨ c ^ r % 13 = 8 ∨ c ^ r % 13 = 11) → a ^ 4 + b ^ 4 ≠ c ^ r

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R3.H2 := by
  intro h1 h2 h3 h4 a b c r c1 c2 c3 c4 c5 c6 c7
  by_cases d1 : c % 16 = 9
  · exact h1 a b c r c1 c2 c3 c4 c5 c6 c7 d1
  by_cases d2 : c ^ r % 5 = 0 ∨ c ^ r % 5 = 3 ∨ c ^ r % 5 = 4
  · exact h2 a b c r c1 c2 c3 c4 c5 c6 c7 d2
  by_cases d3 : c ^ r % 13 = 0 ∨ c ^ r % 13 = 7 ∨ c ^ r % 13 = 8 ∨ c ^ r % 13 = 11
  · exact h3 a b c r c1 c2 c3 c4 c5 c6 c7 d3
  exact h4 a b c r c1 c2 c3 c4 c5 c6 c7 d1 d2 d3

end OMA.R_BealConjecture_beal_conjecture_R3_H2_R1
