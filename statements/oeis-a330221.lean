import Mathlib

namespace OMA.S_oeis_a330221

/-- The condition that the Kronecker symbol of the discriminant at
the prime `p` is one, including the separate criterion at two. -/
def Splits (D : ℤ) (p : ℕ) : Prop :=
  if p = 2 then D % 8 = 1
  else ∃ x : ZMod p, x ≠ 0 ∧ x^2 = (D : ZMod p)

/-- The conjectured replacement of the Minkowski bound by
`sqrt(|D|/4)` in the exponent-two test. Below that bound, the quantity
`4*p^2 - |D|` is negative, so the square exception cannot occur.
Source: https://oeis.org/A330221 -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
      NumberField.discr K < 0 →
      ((∀ x : ClassGroup (NumberField.RingOfIntegers K), x^2 = 1) ↔
        ∀ p : ℕ, p.Prime → 4 * (p : ℤ)^2 < -NumberField.discr K →
          ¬ Splits (NumberField.discr K) p) := by
  sorry

end OMA.S_oeis_a330221
