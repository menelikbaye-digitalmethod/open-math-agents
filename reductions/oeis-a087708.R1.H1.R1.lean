import OMAReductions.R_oeis_a087708_R1
import Mathlib

/-!
Reduction of oeis-a087708.R1.H1: split the four residue classes mod 81 into separate hypotheses.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087708_R1_H1_R1

/-- The class n ≡ 1 (mod 81). -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n % 81 = 1 →
  ∃ k : ℕ, (OMA.S_oeis_a087708.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087708.iter n k

/-- The class n ≡ 10 (mod 81). -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n % 81 = 10 →
  ∃ k : ℕ, (OMA.S_oeis_a087708.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087708.iter n k

/-- The class n ≡ 13 (mod 81). -/
def H3 : Prop := ∀ n : ℕ, 1 ≤ n → n % 81 = 13 →
  ∃ k : ℕ, (OMA.S_oeis_a087708.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087708.iter n k

/-- The class n ≡ 17 (mod 81). -/
def H4 : Prop := ∀ n : ℕ, 1 ≤ n → n % 81 = 17 →
  ∃ k : ℕ, (OMA.S_oeis_a087708.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087708.iter n k

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087708_R1.H1 := by
  intro h1 h2 h3 h4 n hn hr
  rcases hr with h | h | h | h
  · exact h1 n hn h
  · exact h2 n hn h
  · exact h3 n hn h
  · exact h4 n hn h

end OMA.R_oeis_a087708_R1_H1_R1
