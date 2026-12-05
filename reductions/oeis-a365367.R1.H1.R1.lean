import OMAReductions.R_oeis_a365367_R1
import Mathlib

/-!
Reduction of oeis-a365367.R1.H1: split the four residue classes mod 81 into separate hypotheses.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a365367_R1_H1_R1

/-- The class n ≡ 5 (mod 81). -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n % 81 = 5 →
  ∃ m : ℕ, (OMA.S_oeis_a365367.f^[m] (n : ℚ)).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a365367.f^[m] (n : ℚ)

/-- The class n ≡ 8 (mod 81). -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n % 81 = 8 →
  ∃ m : ℕ, (OMA.S_oeis_a365367.f^[m] (n : ℚ)).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a365367.f^[m] (n : ℚ)

/-- The class n ≡ 10 (mod 81). -/
def H3 : Prop := ∀ n : ℕ, 1 ≤ n → n % 81 = 10 →
  ∃ m : ℕ, (OMA.S_oeis_a365367.f^[m] (n : ℚ)).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a365367.f^[m] (n : ℚ)

/-- The class n ≡ 13 (mod 81). -/
def H4 : Prop := ∀ n : ℕ, 1 ≤ n → n % 81 = 13 →
  ∃ m : ℕ, (OMA.S_oeis_a365367.f^[m] (n : ℚ)).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a365367.f^[m] (n : ℚ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a365367_R1.H1 := by
  intro h1 h2 h3 h4 n hn hr
  rcases hr with h | h | h | h
  · exact h1 n hn h
  · exact h2 n hn h
  · exact h3 n hn h
  · exact h4 n hn h

end OMA.R_oeis_a365367_R1_H1_R1
