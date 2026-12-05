import Mathlib

namespace OMA.S_mo_454834

/-- For a real determinant-one matrix, the ratio in the question is the reciprocal
of the modulus of the image of the imaginary unit under its Möbius transformation.
Source: https://mathoverflow.net/questions/454834 -/
theorem main :
    ∀ a b c d : ℝ, a * d - b * c = 1 →
      Real.sqrt ((c ^ 2 + d ^ 2) / (a ^ 2 + b ^ 2)) *
        ‖((a : ℂ) * Complex.I + b) / ((c : ℂ) * Complex.I + d)‖ = 1 := by
  sorry

end OMA.S_mo_454834
