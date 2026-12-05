import OMAReductions.R_oeis_a006884_R1
import Mathlib

/-!
Reduction of oeis-a006884.R1.H1: lift mod-16 Collatz class to two classes mod 32.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a006884_R1_H1_R1

open OMA.S_oeis_a006884

/-- The class n ≡ 7 (mod 32). -/
def H1 : Prop := ∀ n : ℕ, n % 32 = 7 → ∃ k : ℕ, collatz^[k] n = 1

/-- The class n ≡ 23 (mod 32). -/
def H2 : Prop := ∀ n : ℕ, n % 32 = 23 → ∃ k : ℕ, collatz^[k] n = 1

theorem main : H1 → H2 → OMA.R_oeis_a006884_R1.H1 := by
  intro h1 h2 n hn
  have h32 : n % 32 = 7 ∨ n % 32 = 23 := by
    have : n % 32 % 16 = n % 16 := Nat.mod_mod_of_dvd n (by norm_num : 16 ∣ 32)
    omega
  rcases h32 with h | h
  · exact h1 n h
  · exact h2 n h

end OMA.R_oeis_a006884_R1_H1_R1
