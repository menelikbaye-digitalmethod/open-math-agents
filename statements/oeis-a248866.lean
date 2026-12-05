import Mathlib

/-!
# A248866: Infinitely repeated values in the discrete Heilbronn problem

Source: https://oeis.org/A248866
-/

namespace OMA.S_oeis_a248866

abbrev GridPoint (n : ℕ) := Fin n × Fin n

/-- The unsigned determinant gives twice the area, including zero for
three distinct collinear points. -/
def twiceArea {n : ℕ} (a b c : GridPoint n) : ℕ :=
  Int.natAbs (((b.1.val : ℤ) - a.1.val) * ((c.2.val : ℤ) - a.2.val) -
    ((b.2.val : ℤ) - a.2.val) * ((c.1.val : ℤ) - a.1.val))

noncomputable def bestMinArea (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ points : Finset (GridPoint n), points.card = n ∧
    ∀ a ∈ points, ∀ b ∈ points, ∀ c ∈ points,
      a ≠ b → a ≠ c → b ≠ c → d ≤ twiceArea a b c}

/-- Exactly two integers occur infinitely often in the sequence. -/
theorem main :
    {d : ℕ | ( {n : ℕ | 3 ≤ n ∧ bestMinArea n = d} : Set ℕ).Infinite}.encard = 2 := by
  sorry

end OMA.S_oeis_a248866
