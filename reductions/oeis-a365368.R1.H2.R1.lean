import OMAReductions.R_oeis_a365368_R1
import Mathlib

/-!
Reduction of oeis-a365368.R1.H2: split the four residue classes mod 81 into separate hypotheses.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a365368_R1_H2_R1

/-- The class n ≡ 19 (mod 81). -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n % 81 = 19 →
  ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, OMA.S_oeis_a365368.orb n k = m ∧ (n : ℤ) < m

/-- The class n ≡ 22 (mod 81). -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n % 81 = 22 →
  ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, OMA.S_oeis_a365368.orb n k = m ∧ (n : ℤ) < m

/-- The class n ≡ 37 (mod 81). -/
def H3 : Prop := ∀ n : ℕ, 1 ≤ n → n % 81 = 37 →
  ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, OMA.S_oeis_a365368.orb n k = m ∧ (n : ℤ) < m

/-- The class n ≡ 40 (mod 81). -/
def H4 : Prop := ∀ n : ℕ, 1 ≤ n → n % 81 = 40 →
  ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, OMA.S_oeis_a365368.orb n k = m ∧ (n : ℤ) < m

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a365368_R1.H2 := by
  intro h1 h2 h3 h4 n hn hr
  rcases hr with h | h | h | h
  · exact h1 n hn h
  · exact h2 n hn h
  · exact h3 n hn h
  · exact h4 n hn h

end OMA.R_oeis_a365368_R1_H2_R1
