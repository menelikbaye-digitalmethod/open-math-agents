import Mathlib

namespace OMA.S_oeis_a344185

/-- Interpret the binary digits of v as polynomial coefficients over GF(2). -/
noncomputable def binaryPoly (v : ℕ) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range (v.log2 + 1),
    if v.testBit i then Polynomial.X ^ i else 0

/-- The lexicographically first irreducible of degree n, encoded with
its leading coefficient omitted, as in A344185. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {v | v < 2 ^ n ∧ Irreducible (Polynomial.X ^ n + binaryPoly v)}

/-- The product indexed by the nonzero bits of m. -/
def binaryProduct (m x : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (m.log2 + 1), if m.testBit i then 1 + x ^ (2 ^ i) else 1

/-- No term of A344185 is conjectured to have the displayed product form
at a power of two with odd exponent. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ m k : ℕ, Odd k → a n ≠ binaryProduct m (2 ^ k) := by
  sorry

end OMA.S_oeis_a344185
