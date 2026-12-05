import OMAReductions.R_oeis_a072340_R1
import Mathlib

/-!
Reduction of oeis-a072340.R1.H4: split the two residue classes mod 27.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a072340_R1_H4_R1

/-- The class n ≡ 5 (mod 27). -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n % 27 = 5 →
  ∃ m : ℕ, (OMA.S_oeis_a072340.f^[m] ((n : ℚ) / 3)).den = 1

/-- The class n ≡ 23 (mod 27). -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → n % 27 = 23 →
  ∃ m : ℕ, (OMA.S_oeis_a072340.f^[m] ((n : ℚ) / 3)).den = 1

theorem main : H1 → H2 → OMA.R_oeis_a072340_R1.H4 := by
  intro h1 h2 n hn hr
  rcases hr with h | h
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a072340_R1_H4_R1
