import Mathlib

/-! Source: https://mathoverflow.net/questions/297061 -/

namespace OMA.S_mo_297061

/-- Scanning the positions of the ones in the binary representation tests
whether the unique one is at position x. -/
def oneBitGraph (x y : ℕ) : Bool := y.bitIndices == [x]

/-- A total natural-number function is computable exactly when its graph test is computable, but a graph test by scanning binary digits can coexist with superpolynomial output length. -/
theorem main : (∀ f : ℕ → ℕ, Computable f ↔ Computable (fun p : ℕ × ℕ => f p.1 == p.2)) ∧
  (∀ x y : ℕ, oneBitGraph x y = true ↔ 2 ^ x = y) ∧
  (∀ c k : ℕ, ∃ x : ℕ, c * x.size ^ k < (2 ^ x).size) := by sorry

end OMA.S_mo_297061
