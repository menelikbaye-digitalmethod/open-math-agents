import Mathlib

/-!
# A polynomial height bound for twists of hyperelliptic curves

Source: Stanley Yao Xiao, https://mathoverflow.net/questions/378815
-/

namespace OMA.S_mo_378815

open scoped BigOperators

/-- The homogeneous binary form of degree `2 * g + 2` with the given coefficients. -/
def binaryForm {g : ℕ} (coeff : Fin (2 * g + 3) → ℤ) (x y : ℚ) : ℚ :=
  ∑ i, (coeff i : ℚ) * x ^ (i : ℕ) * y ^ (2 * g + 2 - (i : ℕ))

/-- A binary form is nonsingular if its dehomogenization has no repeated root and
the root at infinity, if present, is simple. -/
def IsNonsingular {g : ℕ} (coeff : Fin (2 * g + 3) → ℤ) : Prop :=
  let affine : Polynomial ℚ := ∑ i, Polynomial.C (coeff i : ℚ) * Polynomial.X ^ (i : ℕ)
  Squarefree affine ∧ 2 * g + 1 ≤ affine.natDegree

/-- The height of the given model, including the twist coefficient. -/
noncomputable def modelHeight {g : ℕ} (a : ℤ) (coeff : Fin (2 * g + 3) → ℤ) : ℝ :=
  max ((a.natAbs : ℝ) ^ (1 / ((g : ℝ) + 1)))
    ((Finset.univ.sup (fun i => (coeff i).natAbs) : ℕ) : ℝ)

/-- For fixed genus at least two, the naive height of a rational point is bounded by a
polynomial in the model height, uniformly over the form and the twist. The point height
is the multiplicative height of its image in the base projective line. The pair `x, y`
is a coprime integer representative of that image, and `z` is the corresponding rational
coordinate of weight `g + 1`. -/
theorem main :
    ∀ g : ℕ, 2 ≤ g → ∃ (C : ℝ) (degree : ℕ), 0 < C ∧
      ∀ (a : ℤ) (coeff : Fin (2 * g + 3) → ℤ), a ≠ 0 → IsNonsingular coeff →
        ∀ (x y : ℤ) (z : ℚ), Nat.Coprime x.natAbs y.natAbs →
          (a : ℚ) * z ^ 2 = binaryForm coeff (x : ℚ) (y : ℚ) →
          ((max x.natAbs y.natAbs : ℕ) : ℝ) ≤ C * modelHeight a coeff ^ degree := by
  sorry

end OMA.S_mo_378815
