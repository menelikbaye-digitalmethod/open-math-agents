import Mathlib

/-!
# Positive ternary quadratic forms in the same genus that represent the same numbers

Source: https://mathoverflow.net/questions/152889
Credit: Sudharsan Rajendiran

Will Jagy reports two pairs of irregular positive integral ternary quadratic forms, each pair in
the same genus (discriminants 232 and 648), that represent exactly the same integers up to
`10^6`, and says he cannot prove these relationships:

* `3x² + 3y² + 7z² + yz + 2zx + xy` and `3x² + 5y² + 5z² + 3yz + zx + 3xy`;
* `5x² + 5y² + 8z² + 4zx + 3xy` and `5x² + 7y² + 7z² + 6yz + zx + 5xy`.

We state the conjectured relationships: in each pair, the two forms represent the same set of
integers (with `x, y, z` ranging over `ℤ`).
-/

namespace OMA.S_mo_152889

/-- The set of integers represented by a ternary form `Q`. -/
def Rep (Q : ℤ → ℤ → ℤ → ℤ) : Set ℤ :=
  {n : ℤ | ∃ x y z : ℤ, Q x y z = n}

/-- `3x² + 3y² + 7z² + yz + 2zx + xy`. -/
def Q₁ (x y z : ℤ) : ℤ := 3 * x ^ 2 + 3 * y ^ 2 + 7 * z ^ 2 + y * z + 2 * z * x + x * y

/-- `3x² + 5y² + 5z² + 3yz + zx + 3xy`. -/
def Q₂ (x y z : ℤ) : ℤ := 3 * x ^ 2 + 5 * y ^ 2 + 5 * z ^ 2 + 3 * y * z + z * x + 3 * x * y

/-- `5x² + 5y² + 8z² + 4zx + 3xy`. -/
def Q₃ (x y z : ℤ) : ℤ := 5 * x ^ 2 + 5 * y ^ 2 + 8 * z ^ 2 + 4 * z * x + 3 * x * y

/-- `5x² + 7y² + 7z² + 6yz + zx + 5xy`. -/
def Q₄ (x y z : ℤ) : ℤ := 5 * x ^ 2 + 7 * y ^ 2 + 7 * z ^ 2 + 6 * y * z + z * x + 5 * x * y

theorem main : Rep Q₁ = Rep Q₂ ∧ Rep Q₃ = Rep Q₄ := by
  sorry

end OMA.S_mo_152889
