import Mathlib

/-!
# Inversion of a 2 × 2 skew-symmetric matrix

The question notes that inversion preserves invertible skew-symmetric matrices.
In the n = 2 case, we verify the explicit inverse of the matrix with
upper-right entry a: it has upper-right entry -1/a.

Source: https://mathoverflow.net/questions/237860
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_237860

def skew (a : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := ![![0,a], ![-a,0]]

theorem main : ∀ a : ℚ, a ≠ 0 →
    skew a * skew (-a⁻¹) = 1 ∧ skew (-a⁻¹) * skew a = 1 := by sorry

end OMA.S_mo_237860