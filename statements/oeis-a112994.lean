import Mathlib

/-!
# A112994: numbers whose cubes are exclusionary

Source: https://oeis.org/A112994
Author of the entry: Lekraj Beedassy, Oct 13 2005.

Name (from the entry): "Numbers whose cubes are exclusionary: numbers k such that k has no
repeated digits and k and k^3 have no digits in common."

Conjecture (from the entry): "Conjectured to be complete." The entry lists 42 terms:
2, 3, 7, 8, 27, 43, 47, 48, 52, 53, 63, 68, 92, 157, 172, 187, 192, 263, 378, 408, 423, 458, 468,
478, 487, 527, 587, 608, 648, 692, 823, 843, 918, 1457, 1587, 1592, 4657, 4732, 5692, 6058, 6378,
7658. (The entry also records: "Data are complete: there are 42 terms." - Michael S. Branicky,
Aug 27 2021, by an exhaustive computer search.)

Formalization notes.
* `exclusionary k` says that the decimal digit list of k (`Nat.digits 10 k`) has no repeated
  entry and that no digit of k occurs among the decimal digits of k^3.
* The sequence consists of positive integers (k = 0 has the digit 0 in common with 0^3 = 0;
  `Nat.digits 10 0` is the empty list, so positivity is stated explicitly).
* Completeness is stated as: a positive integer k is exclusionary if and only if it is one of
  the 42 listed terms.
-/

namespace OMA.S_oeis_a112994

/-- k has no repeated digits, and k and k^3 have no digits in common. -/
def exclusionary (k : ℕ) : Prop :=
  (Nat.digits 10 k).Nodup ∧ ∀ d ∈ Nat.digits 10 k, d ∉ Nat.digits 10 (k ^ 3)

/-- The 42 terms listed in the entry. -/
def terms : List ℕ :=
  [2, 3, 7, 8, 27, 43, 47, 48, 52, 53, 63, 68, 92, 157, 172, 187, 192, 263, 378, 408, 423, 458,
    468, 478, 487, 527, 587, 608, 648, 692, 823, 843, 918, 1457, 1587, 1592, 4657, 4732, 5692,
    6058, 6378, 7658]

theorem main : ∀ k : ℕ, (0 < k ∧ exclusionary k) ↔ k ∈ terms := by
  sorry

end OMA.S_oeis_a112994
