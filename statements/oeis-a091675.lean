import Mathlib

/-!
# OEIS A091675: base-4 Reverse and Add! trajectories that do not join

Source: https://oeis.org/A091675
Credit: Sudharsan Rajendiran

A091675 lists the positive integers n whose trajectory under the Reverse and Add! operation in base 4
(presumably) does not join the trajectory of any m < n. The entry conjectures that the base-4
trajectories of the listed terms do not join (no two of them ever reach a common value); this was
checked for 1000 steps, and for 5000 steps for pairs from 1, 3, 21, 22, 26, 29, 31, 55.
We state: for any two different terms in the data list of the entry, no iterate of one equals any
iterate of the other.

Conventions: Reverse and Add! in base 4 maps n to n + (n with its base-4 digits reversed), written
n + Nat.ofDigits 4 (Nat.digits 4 n).reverse. The trajectory of n is {R^[i] n | i ∈ ℕ}, including n.
The list below is the full data section of the entry (49 terms).
-/

namespace OMA.S_oeis_a091675

/-- One Reverse and Add! step in base 4. -/
def R (n : ℕ) : ℕ := n + Nat.ofDigits 4 (Nat.digits 4 n).reverse

/-- The listed terms of A091675. -/
def terms : List ℕ :=
  [1, 3, 21, 22, 26, 29, 31, 55, 256, 258, 262, 266, 269, 271, 282, 286, 287, 302, 312,
    413, 479, 511, 519, 551, 555, 719, 795, 799, 1026, 1029, 1034, 1037, 1066, 1549,
    1790, 2863, 3087, 3119, 4096, 4098, 4102, 4104, 4106, 4108, 4109, 4113, 4114, 4116, 4117]

theorem main : ∀ a ∈ terms, ∀ b ∈ terms, a ≠ b → ∀ i j : ℕ, R^[i] a ≠ R^[j] b := by
  sorry

end OMA.S_oeis_a091675
