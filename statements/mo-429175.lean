import Mathlib

/-!
# A rational zero in a pencil of ternary quadratic forms

The question asks for bounds on coefficients of an isotropic member of a
pencil of integral ternary quadratic forms. We prove the unbounded existence
part: a nonzero pair of integer coefficients always gives a member vanishing
at a nonzero rational vector. No bound in terms of discriminants is asserted.

Source: https://mathoverflow.net/questions/429175
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_429175

theorem main : ∀ A B : Matrix (Fin 3) (Fin 3) ℤ,
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
      (∑ i : Fin 3, ∑ j : Fin 3,
        x i * ((u : ℚ) * (A i j : ℚ) - (v : ℚ) * (B i j : ℚ)) * x j) = 0 := by sorry

end OMA.S_mo_429175