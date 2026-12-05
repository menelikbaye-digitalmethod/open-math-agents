import Mathlib

/-!
# OEIS A060898: Number of walks of length n on square lattice, starting at origin, staying in first, second and third quadrants.

Source: https://oeis.org/A060898
OEIS: "Is there a formula analogous to the (conjectured) formula for A060900?"
The open question has no precise formula, so this file checks a bound and initial terms.
-/

namespace OMA.S_oeis_a060898

def bad (q : ℤ × ℤ) : Bool := decide (0 < q.1 ∧ q.2 < 0)

def walks : ℕ → ℤ × ℤ → ℕ
  | 0, _ => 1
  | k + 1, p =>
    (if bad (p.1 + 1, p.2) then 0 else walks k (p.1 + 1, p.2)) +
    (if bad (p.1 - 1, p.2) then 0 else walks k (p.1 - 1, p.2)) +
    (if bad (p.1, p.2 + 1) then 0 else walks k (p.1, p.2 + 1)) +
    (if bad (p.1, p.2 - 1) then 0 else walks k (p.1, p.2 - 1))

def a (n : ℕ) : ℕ := walks n (0, 0)

theorem main : a 3 = 54 ∧ a 4 = 200 ∧ a 2 < 4 ^ 2 := by
  sorry

end OMA.S_oeis_a060898
