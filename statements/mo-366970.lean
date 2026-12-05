import Mathlib

/-!
# Potential p-Norm on Tuples of Positive Operators

Source: https://mathoverflow.net/questions/366970
Problem on MathOverflow (CC BY-SA 4.0).

For a complex Hilbert space `H` and positive bounded linear operators
`A, B ∈ B(H)_+`, define the candidate `p`-norm functional for `p > 0`:
`‖(A, B)‖_p = ‖A ^ p + B ^ p‖ ^ (1 / p)`.

When `dim_ℂ H ≥ 2`, this functional satisfies the triangle inequality on
`B(H)_+^2` if and only if `1 ≤ p ≤ 2`.
-/

namespace OMA.S_mo_366970

/-- The candidate `p`-norm functional on pairs of positive operators `(A, B) ∈ B(H)_+^2`:
`‖(A, B)‖_p = ‖A ^ p + B ^ p‖ ^ (1 / p)`. -/
noncomputable def tuplePNorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (p : ℝ) (A B : H →L[ℂ] H) : ℝ :=
  ‖CFC.rpow A p + CFC.rpow B p‖ ^ (1 / p)

/-- For any complex Hilbert space `H` of dimension at least 2 and any `p > 0`, the functional
`(A, B) ↦ ‖A ^ p + B ^ p‖ ^ (1 / p)` satisfies the triangle inequality on `B(H)_+^2` if and only
if `1 ≤ p ≤ 2`. -/
theorem main :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      2 ≤ Module.rank ℂ H →
      ∀ p : ℝ, 0 < p →
        ((∀ A₁ B₁ A₂ B₂ : H →L[ℂ] H,
            0 ≤ A₁ → 0 ≤ B₁ → 0 ≤ A₂ → 0 ≤ B₂ →
            tuplePNorm p (A₁ + A₂) (B₁ + B₂) ≤ tuplePNorm p A₁ B₁ + tuplePNorm p A₂ B₂) ↔
          1 ≤ p ∧ p ≤ 2) := by
  sorry

end OMA.S_mo_366970
