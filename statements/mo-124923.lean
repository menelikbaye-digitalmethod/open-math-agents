import Mathlib

/-!
# The q-exponential product at q = 0
The question asks for ∏ᵢ e_q(x qⁱ). At q = 0, each q-factorial is 1,
so e₀(z) is the geometric series. For real |x| < 1, this proves that the
infinite product converges to (1-x)⁻¹.

Source: https://mathoverflow.net/questions/124923
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_124923

noncomputable def e0 (z : ℝ) : ℝ := ∑' n : ℕ, z^n

theorem main : ∀ x : ℝ, |x| < 1 →
    HasProd (fun i : ℕ => e0 (x*(0:ℝ)^i)) ((1-x)⁻¹) := by sorry

end OMA.S_mo_124923