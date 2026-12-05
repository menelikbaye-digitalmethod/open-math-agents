import Mathlib
/-! # Quantum dynamics on varieties: asymptotic quantum trace distance on SHL varieties
https://mathoverflow.net/questions/88214

Singular-value coordinates: left and right unitary frames and a complex diagonal.
The second bound uses the normalized identity against all singular approximants.
-/
namespace OMA.S_mo_88214
open Matrix
abbrev M (k : ℕ) := Matrix (Fin k) (Fin k) ℂ
noncomputable def rep {k : ℕ} (U V : Matrix.unitaryGroup (Fin k) ℂ) (d : Fin k → ℂ) : M k :=
  U.val * diagonal d * V.val
noncomputable def mass {k : ℕ} (d : Fin k → ℂ) : ℝ := ∑ i, ‖d i‖
theorem main : ∀ k : ℕ, 2 ≤ k → ( (∀ (U V : Matrix.unitaryGroup (Fin k) ℂ) (d : Fin k → ℝ),
    (∀ i, 0 ≤ d i) → (∑ i, d i) = 1 →
    ∃ (b e : Fin k → ℂ), (∃ i, b i = 0) ∧ mass b = 1 ∧
    rep U V (fun i => (d i : ℂ)) - rep U V b = rep U V e ∧ mass e / 2 ≤ 1 / (k : ℝ)) ∧
    ∀ (B : M k) (U V : Matrix.unitaryGroup (Fin k) ℂ) (e : Fin k → ℂ), B.det = 0 →
      (k : ℂ)⁻¹ • (1 : M k) - B = rep U V e → 1 / (2 * (k : ℝ)) ≤ mass e / 2) := by sorry
end OMA.S_mo_88214
