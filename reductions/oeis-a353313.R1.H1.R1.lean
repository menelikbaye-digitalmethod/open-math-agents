import OMAReductions.R_oeis_a353313_R1
import Mathlib

/-!
Reduction of oeis-a353313.R1.H1: split the two residue classes mod 27.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a353313_R1_H1_R1

open OMA.S_oeis_a353313

/-- The class n ≡ 10 (mod 27). -/
def H1 : Prop := ∀ n : ℕ, n % 27 = 10 →
  ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

/-- The class n ≡ 19 (mod 27). -/
def H2 : Prop := ∀ n : ℕ, n % 27 = 19 →
  ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1.H1 := by
  intro h1 h2 n hr
  rcases hr with h | h
  · exact h1 n h
  · exact h2 n h

end OMA.R_oeis_a353313_R1_H1_R1
