import Mathlib

/-! Source: https://mathoverflow.net/questions/370501 -/

namespace OMA.S_mo_370501

open PowerSeries
open scoped PowerSeries BigOperators

/-- The Taylor tail after removing the simple pole and the constant Stieltjes term. -/
noncomputable def tail (γ : ℕ → ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n => (-1 : ℝ) ^ (n + 1) * γ (n + 1) / ((n + 1).factorial : ℝ)

/-- The local variable reciprocal to the zeta value after subtracting its constant Stieltjes term. -/
noncomputable def reciprocalExpansion (γ : ℕ → ℝ) : ℝ⟦X⟧ :=
  X * (1 + X ^ 2 * tail γ)⁻¹

/-- A recursive formal inverse expansion for the shifted reciprocal of the Stieltjes expansion, whose quadratic coefficient vanishes. -/
theorem main : ∀ γ : ℕ → ℝ, ∃ Q : ℝ⟦X⟧,
    (reciprocalExpansion γ).subst Q = X ∧
    Q.subst (reciprocalExpansion γ) = X ∧
    Q.coeff 0 = 0 ∧ Q.coeff 1 = 1 ∧ Q.coeff 2 = 0 ∧
    ∀ n : ℕ, Q.coeff (n + 2) =
      -PowerSeries.coeff (n + 2) ((reciprocalExpansion γ).subst
        (∑ i : Fin (n + 2), C (Q.coeff i.val) * X ^ i.val)) := by sorry

end OMA.S_mo_370501
