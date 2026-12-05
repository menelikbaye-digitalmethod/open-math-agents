import Mathlib

/-!
# Notions of β-Hölder smoothness when β ∈ (1,2]: are they equivalent?

Source: https://mathoverflow.net/questions/317047
Credit: @xor2k

The question reads:
  For fixed d ≥ 1 and β ∈ (1,2], consider the following two classes of functions:
  - Let H^β denote the collection of all C^1 functions φ : R^d → R for which there exists
    L > 0 such that ‖∇φ(y) − ∇φ(x)‖_2 ≤ L‖y − x‖_2^(β−1) for all x, y ∈ R^d.
  - Let H̃^β denote the collection of all C^1 functions φ : R^d → R for which there exists
    L̃ > 0 such that |φ(y) − φ(x) − ∇φ(x)^T(y − x)| ≤ L̃‖y − x‖_2^β for all x, y ∈ R^d.
  Is it true that H^β = H̃^β? I believe the answer is yes if either d = 1 or β = 2, but I
  can't see how to tackle the general case.

What is stated: the answer YES, the equality of the two classes for every d ≥ 1 and every
β with 1 < β ≤ 2. (The inclusion of H^β in H̃^β is noted as easy in the question; the
statement is the equality, both inclusions.)

Conventions:
* R^d is `EuclideanSpace ℝ (Fin d)`, whose norm is the Euclidean norm ‖ ‖_2.
* C^1 is `ContDiff ℝ 1 φ`; ∇φ(x) is Mathlib's `gradient φ x`, the vector of
  `EuclideanSpace ℝ (Fin d)` that represents the derivative of φ at x, and ∇φ(x)^T(y − x)
  is the inner product of ∇φ(x) and y − x.
* The powers are real powers (`Real.rpow`); at ‖y − x‖ = 0 both sides vanish since β > 1.
-/

namespace OMA.S_mo_317047

/-- The class `H^β`: `C^1` functions whose gradient is `(β-1)`-Hölder. -/
def H (d : ℕ) (β : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {φ | ContDiff ℝ 1 φ ∧ ∃ L : ℝ, 0 < L ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
    ‖gradient φ y - gradient φ x‖ ≤ L * ‖y - x‖ ^ (β - 1)}

/-- The class `H̃^β`: `C^1` functions with a first-order Taylor remainder of order `β`. -/
def Htilde (d : ℕ) (β : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {φ | ContDiff ℝ 1 φ ∧ ∃ L : ℝ, 0 < L ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
    |φ y - φ x - inner ℝ (gradient φ x) (y - x)| ≤ L * ‖y - x‖ ^ β}

/-- For every `d ≥ 1` and `β ∈ (1, 2]`, the classes `H^β` and `H̃^β` coincide. -/
theorem main : ∀ d : ℕ, 1 ≤ d → ∀ β : ℝ, 1 < β → β ≤ 2 → H d β = Htilde d β := by
  sorry

end OMA.S_mo_317047
