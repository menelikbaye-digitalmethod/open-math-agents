import Mathlib

/-!
# Linear recurrence of greedy harmonic blocks with shift four

Clark Kimberling's A225919 starts at endpoint 1 with threshold 1. It chooses
the first later endpoint whose sum of 1/(k+4) exceeds the preceding threshold,
then uses that block sum as the new threshold. As in the source example,
the implementation's term at index zero corresponds to the first endpoint.

Source: https://oeis.org/A225919 (OEIS Foundation, CC BY-SA 4.0).
Credit: @RoaringRagnar
-/

namespace OMA.S_oeis_a225919

def mass (h x y : ℕ) : ℚ := harmonic (y+h) - harmonic (x+h)

noncomputable def blocks (h : ℕ) : ℕ → ℕ × ℚ
  | 0 => (1, 1)
  | n+1 =>
    let (x, t) := blocks h n
    let y := sInf {k : ℕ | t < mass h x k}
    (y, mass h x y)

noncomputable def a (h n : ℕ) : ℤ := (blocks h n).1

/-- The coefficients are constant and indexed from the oldest term. -/
def linearlyRecurrent (h : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ c : Fin d → ℚ, ∀ n : ℕ,
    (a h (n+d) : ℚ) = ∑ i : Fin d, c i * (a h (n+i.val) : ℚ)

theorem main : linearlyRecurrent 4 := by
  sorry

end OMA.S_oeis_a225919
