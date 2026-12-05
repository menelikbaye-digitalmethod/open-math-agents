import OMAReductions.R_oeis_a261671_R1
import Mathlib

/-!
Reduction of oeis-a261671.R1.H3: lift the mod-32 class to two classes mod 64.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a261671_R1_H3_R1

open OMA.S_oeis_a261671

/-- The class d ≡ 17 (mod 64). -/
def H1 : Prop := ∀ d : ℕ, d % 64 = 17 → ∃ k : ℕ, f^[k] d ∈ ({1, 9, 33} : Finset ℕ)

/-- The class d ≡ 49 (mod 64). -/
def H2 : Prop := ∀ d : ℕ, d % 64 = 49 → ∃ k : ℕ, f^[k] d ∈ ({1, 9, 33} : Finset ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a261671_R1.H3 := by
  intro h1 h2 d hd
  have h64 : d % 64 = 17 ∨ d % 64 = 49 := by
    have : d % 64 % 32 = d % 32 := Nat.mod_mod_of_dvd d (by norm_num : 32 ∣ 64)
    omega
  rcases h64 with h | h
  · exact h1 d h
  · exact h2 d h

end OMA.R_oeis_a261671_R1_H3_R1
