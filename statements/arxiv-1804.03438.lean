import Mathlib

namespace OMA.S_arxiv_1804_03438

open scoped InnerProductSpace

/-- The frame inequalities for the orbit of an invertible bounded operator. -/
def HasOrbitFrameBounds {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : (H →L[ℂ] H)ˣ) (f : H) (A B : ℝ) : Prop :=
  ∀ x : H,
    let coeff : ℤ → ℝ := fun j => ‖⟪x, (↑(T ^ j) : H →L[ℂ] H) f⟫_ℂ‖ ^ 2
    Summable coeff ∧ A * ‖x‖ ^ 2 ≤ ∑' j, coeff j ∧ ∑' j, coeff j ≤ B * ‖x‖ ^ 2

/--
Ole Christensen, Marzieh Hasannasab, and Friedrich Philipp,
*Frame properties of operator orbits*, arXiv:1804.03438v2,
Corollary 4.5 (https://arxiv.org/abs/1804.03438).

If a bi-infinite orbit is a frame with bounds A and B, every integer
power of the operator and of its adjoint is bounded below by √(A/B).
-/
theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : (H →L[ℂ] H)ˣ) (f : H) (A B : ℝ), 0 < A → 0 < B →
    HasOrbitFrameBounds T f A B →
    ∀ (n : ℤ) (x : H),
      Real.sqrt (A / B) * ‖x‖ ≤ ‖(↑(T ^ n) : H →L[ℂ] H) x‖ ∧
      Real.sqrt (A / B) * ‖x‖ ≤ ‖(↑(T ^ n) : H →L[ℂ] H).adjoint x‖ := by sorry

end OMA.S_arxiv_1804_03438
