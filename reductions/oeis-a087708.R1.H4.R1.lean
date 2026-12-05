import OMAReductions.R_oeis_a087708_R1
import Mathlib

/-!
Reduction of oeis-a087708.R1.H4: split the four residue classes mod 81 into separate hypotheses.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087708_R1_H4_R1

/-- The class n ≡ 64 (mod 81). -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n % 81 = 64 →
  ∃ k : ℕ, (OMA.S_oeis_a087708.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087708.iter n k

/-- The class n ≡ 65 (mod 81). -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n % 81 = 65 →
  ∃ k : ℕ, (OMA.S_oeis_a087708.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087708.iter n k

/-- The class n ≡ 71 (mod 81). -/
def H3 : Prop := ∀ n : ℕ, 1 ≤ n → n % 81 = 71 →
  ∃ k : ℕ, (OMA.S_oeis_a087708.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087708.iter n k

/-- The class n ≡ 80 (mod 81). -/
def H4 : Prop := ∀ n : ℕ, 1 ≤ n → n % 81 = 80 →
  ∃ k : ℕ, (OMA.S_oeis_a087708.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087708.iter n k

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087708_R1.H4 := by
  intro h1 h2 h3 h4 n hn hr
  rcases hr with h | h | h | h
  · exact h1 n hn h
  · exact h2 n hn h
  · exact h3 n hn h
  · exact h4 n hn h

end OMA.R_oeis_a087708_R1_H4_R1
