import Mathlib

/-!
# A036559 — Missing squared distances in Barlow packings

See https://oeis.org/A036559 for the conjecture and https://oeis.org/A036558 for
the quadratic-form description of the attainable distances. J. H. Conway and
N. J. A. Sloane contributed both entries.
-/

namespace OMA.S_oeis_a036559

/-- The squared distances in A036558, at sphere diameter `√3`. -/
def Attainable (n : ℕ) : Prop :=
  ∃ x y z : ℤ,
    (n : ℤ) = x ^ 2 + x * y + y ^ 2 + 2 * z ^ 2 ∧
      (2 ≤ |z| ∨ (3 : ℤ) ∣ (n : ℤ))

/-- The positive squared distances excluded from every Barlow packing are the six listed
exceptions and the stated families of multiples of powers of four. -/
theorem main :
    ∀ n : ℕ, 0 < n →
      (¬ Attainable n ↔
        n ∈ ({2, 5, 14, 23, 38, 230} : Finset ℕ) ∨
          ∃ e b : ℕ, n = 4 ^ e * b ∧ (b = 1 ∨ b = 7 ∨ b = 13 ∨ b % 16 = 10)) := by
  sorry

end OMA.S_oeis_a036559
