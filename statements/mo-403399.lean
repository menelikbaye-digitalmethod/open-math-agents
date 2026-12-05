import Mathlib

/-!
# Three totient-image counts for n = 10
The question asks for the cardinalities of the image sets Sₙ, Tₙ and Rₙ.
This computes them at n = 10, using the positive divisors of each index
for d(i).

Source: https://mathoverflow.net/questions/403399
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_403399

def indices : Finset ℕ := Finset.Icc 1 10

theorem main : (indices.image Nat.totient).card = 4 ∧
    (indices.image fun i => (Nat.totient i)^i).card = 9 ∧
    (indices.image fun i => (Nat.totient i)^(Nat.divisors i).card).card = 7 := by sorry

end OMA.S_mo_403399