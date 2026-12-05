import Mathlib

namespace OMA.S_mo_408803

/-- The element `a + b√2 + c√3 + d√6` of `ℤ[√2, √3]`, a subring of the ring of integers of
`K = ℚ(√2, √3)`, viewed inside `ℝ`. -/
noncomputable def elt (a b c d : ℤ) : ℝ :=
  a + b * Real.sqrt 2 + c * Real.sqrt 3 + d * Real.sqrt 6

/-- The norm `N_{K/ℚ}(a + b√2 + c√3 + d√6)`: the product of the four Galois conjugates
`√2 ↦ ±√2`, `√3 ↦ ±√3`. -/
noncomputable def N (a b c d : ℤ) : ℝ :=
  elt a b c d * elt a (-b) c (-d) * elt a b (-c) (-d) * elt a (-b) (-c) d

/-- Question 2: an element of norm `±23` dividing `5 + √2`. There is one of norm `-23`, which
divides `5 + √2` inside `ℤ[√2, √3]`, so the factorization of `5 + √2` (of norm `23²`) does not
contradict unique factorization; the norm need not be positive. -/
theorem main :
    ∃ a b c d : ℤ, N a b c d = -23 ∧
      ∃ e f g h : ℤ, elt a b c d * elt e f g h = 5 + Real.sqrt 2 := by
  sorry

end OMA.S_mo_408803
