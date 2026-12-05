import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# An omega bound for the generalized Chebyshev function

Source: https://mathoverflow.net/questions/365495
Credit: @NicholasWierenga
-/

namespace OMA.S_mo_365495

open Filter

/-- The sum of the von Mangoldt function weighted by the character up to `x`. -/
noncomputable def psi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)

/-- The supremum of the real parts of the zeros of the character's L-function.
The principal character has a pole at `s = 1`. -/
noncomputable def theta {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℝ :=
  sSup {σ : ℝ | ∃ s : ℂ, s.re = σ ∧ (χ ≠ 1 ∨ s ≠ 1) ∧ χ.LFunction s = 0}

noncomputable def principalIndicator {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact if χ = 1 then 1 else 0

/-- The unsigned omega bound is a positive lower bound on the magnitude of the
normalized error at arbitrarily large real arguments. -/
theorem main : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ε : ℝ), 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ x : ℝ in atTop,
      c * x ^ (theta χ - ε) ≤ ‖psi χ x - principalIndicator χ * (x : ℂ)‖ := by
  sorry

end OMA.S_mo_365495
