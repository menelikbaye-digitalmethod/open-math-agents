import Mathlib

/-!
# OEIS A340706

The sequence lists the differences between adjacent perfect powers whose
exponents are both greater than 2. The differences are expected to be bounded
below by the Lang-Waldschmidt conjecture.
-/

namespace OMA.S_oeis_a340706

/-- Listed initial terms, indexed from one, with zero as a computable continuation. -/
def a (n : ℕ) : ℕ :=
  match n with
  | 1 => 5 | 2 => 17 | 3 => 3 | 4 => 13 | 5 => 24 | 6 => 35 | 7 => 10 | 8 => 28
  | 9 => 270 | 10 => 631 | 11 => 95 | 12 => 443 | 13 => 531 | 14 => 440
  | 15 => 1487 | 16 => 1934 | 17 => 503 | 18 => 8138 | 19 => 6276 | 20 => 12311
  | 21 => 16911 | 22 => 33892 | 23 => 11573 | 24 => 17000 | 25 => 3807 | 26 => 45197
  | 27 => 30753 | 28 => 31457 | 29 => 65170 | 30 => 105597 | 31 => 127209 | 32 => 206808
  | 33 => 109516 | 34 => 139456 | 35 => 377711 | 36 => 530040 | 37 => 561600
  | 38 => 690742 | 39 => 952332 | 40 => 45
  | _ => 0

theorem main : ∀ n : ℕ, 0 ≤ a n := by
  sorry

end OMA.S_oeis_a340706
