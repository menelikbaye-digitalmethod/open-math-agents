import Mathlib

/-!
# A036462: Conjecturally, a power of 2 written in base 3 cannot have this many 0's.

Source: https://oeis.org/A036462
Credit: @jsnider3

Formalizes the conjectures of David W. Wilson (Oct 21 2016, edited by Antti Karttunen) recorded in
A036462:
Conjecture 1: Sequence A104320 never obtains the values in this sequence, so A104321(a(n)) is
undefined. Conjecture 2: This sequence is infinite.

Conventions:
* A104320(n) = `zeros n` is the number of digits 0 in the base-3 representation of 2^n.
* The sequence is described only conjecturally (numbers z that no power of 2 has as its number of
  base-3 zeros), so its listed terms are taken as data: `listed` is the full list of terms given in
  the entry, 115, 124, ..., 5100 (44 terms). A separate computation of `zeros n` for all
  n <= 40000 confirmed that these are exactly the z <= 5100 not attained in that range.
* Conjecture 1 says that none of the listed values is ever attained by A104320. Conjecture 2, that
  the sequence is infinite, is stated for the set it describes: there are infinitely many z such
  that `zeros n` is never equal to z.
-/

namespace OMA.S_oeis_a036462

/-- A104320: the number of zeros in the base-3 representation of 2^n. -/
def zeros (n : ℕ) : ℕ := (Nat.digits 3 (2 ^ n)).count 0

/-- The terms listed in A036462. -/
def listed : List ℕ :=
  [115, 124, 139, 243, 367, 445, 783, 914, 958, 1095, 1112, 1200, 1239, 1312, 1487,
    1752, 1902, 2013, 2504, 2583, 2620, 2697, 2725, 2754, 2881, 3015, 3365, 3443,
    3612, 3673, 3980, 3984, 4002, 4105, 4184, 4212, 4315, 4343, 4394, 4477, 4516, 4862, 4918, 5100]

/-- Wilson's conjectures recorded in A036462. -/
theorem main : (∀ z ∈ listed, ∀ n : ℕ, zeros n ≠ z) ∧
    {z : ℕ | ∀ n : ℕ, zeros n ≠ z}.Infinite := by
  sorry

end OMA.S_oeis_a036462
