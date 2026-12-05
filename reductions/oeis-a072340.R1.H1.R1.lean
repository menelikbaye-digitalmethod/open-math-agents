import OMAReductions.R_oeis_a072340_R1
import Mathlib

/-!
Reduction of oeis-a072340.R1.H1: split the two residue classes mod 27.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a072340_R1_H1_R1

/-- The class n ≡ 1 (mod 27). -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n % 27 = 1 →
  ∃ m : ℕ, (OMA.S_oeis_a072340.f^[m] ((n : ℚ) / 3)).den = 1

/-- The class n ≡ 10 (mod 27). -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → n % 27 = 10 →
  ∃ m : ℕ, (OMA.S_oeis_a072340.f^[m] ((n : ℚ) / 3)).den = 1

theorem main : H1 → H2 → OMA.R_oeis_a072340_R1.H1 := by
  intro h1 h2 n hn hr
  rcases hr with h | h
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a072340_R1_H1_R1
