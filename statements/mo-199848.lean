import Mathlib
/-! # An affine solution of the prescribed-speed equation
For one spatial dimension, constant prescribed σ, and affine initial data
p x+b, the function p x+b+σ√(1+p²)t is a global smooth solution. The theorem
verifies its initial value and both derivatives, which satisfy the PDE in the
question. This is a special case rather than a general existence theorem.
Source: https://mathoverflow.net/questions/199848
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_199848
noncomputable def u (p b s t x : ℝ) : ℝ := p*x+b+s*Real.sqrt (1+p^2)*t
theorem main : ∀ p b s t x : ℝ,
  u p b s 0 x = p*x+b ∧
  HasDerivAt (fun τ => u p b s τ x) (s*Real.sqrt (1+p^2)) t ∧
  HasDerivAt (fun y => u p b s t y) p x := by sorry
end OMA.S_mo_199848