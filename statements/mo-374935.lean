import Mathlib

/-! # Are there algebras or vector spaces with norms connected to factors of π or exp(-γ)?
Source: https://mathoverflow.net/questions/374935

An affirmative example in the usual complex normed algebra: the principal
logarithms of the roots of unity -1 and i have moduli π and π/2.
Neither element is defined by scaling a vector by the desired norm.
-/
namespace OMA.S_mo_374935

theorem main : ‖Complex.log (-1)‖ = Real.pi ∧ ‖Complex.log Complex.I‖ = Real.pi / 2 := by sorry

end OMA.S_mo_374935
