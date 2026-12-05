import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# "Signature Changing" Generalization of Lie Algebra?

Source: https://mathoverflow.net/questions/295150
Credit: @yhay81

The question asks for the name of a structure and gives an example: the vector fields
`zY - yZ`, `xZ - zX`, `yX - xY`, `wtX + x(vT - U)`, `wtY + y(vT - U)`, `wtZ + z(vT - U)` on `ℝ⁷`
with coordinates `(t, u, v, w, x, y, z)` and partial derivatives `(T, U, V, W, X, Y, Z)`, and
states: "The invariants are `v`, `w`, `s ≡ t + uv` and `r² ≡ x² + y² + z² + 2wtu + vwu²`."
That claim is stated here: each of the six vector fields annihilates each of the four
functions.

The functions are polynomials in the seven coordinates, so the statement is made in the real
polynomial ring `ℝ[t, u, v, w, x, y, z]` (variables `X 0, ..., X 6` in this order): a vector field
`∑ cᵢ ∂ᵢ` with polynomial coefficients acts by `P ↦ ∑ cᵢ ∂P/∂xᵢ`.

Not stated here: the question itself (a name for the structure), the remarks on brackets, orbits
and "Lie domains", and the formula for the "derived invariant" `wr² - vs²`.
-/

namespace OMA.S_mo_295150

open MvPolynomial

/-- The coordinates `t, u, v, w, x, y, z`. -/
noncomputable abbrev t : MvPolynomial (Fin 7) ℝ := X 0
noncomputable abbrev u : MvPolynomial (Fin 7) ℝ := X 1
noncomputable abbrev v : MvPolynomial (Fin 7) ℝ := X 2
noncomputable abbrev w : MvPolynomial (Fin 7) ℝ := X 3
noncomputable abbrev x : MvPolynomial (Fin 7) ℝ := X 4
noncomputable abbrev y : MvPolynomial (Fin 7) ℝ := X 5
noncomputable abbrev z : MvPolynomial (Fin 7) ℝ := X 6

/-- The vector field `∑ cᵢ ∂ᵢ` applied to `P`. -/
noncomputable def act (c : Fin 7 → MvPolynomial (Fin 7) ℝ) (P : MvPolynomial (Fin 7) ℝ) :
    MvPolynomial (Fin 7) ℝ :=
  ∑ i, c i * pderiv i P

/-- The coefficient vectors (in the order `T, U, V, W, X, Y, Z`) of the six vector fields. -/
noncomputable def fields : Fin 6 → Fin 7 → MvPolynomial (Fin 7) ℝ :=
  ![![0, 0, 0, 0, 0, z, -y],
    ![0, 0, 0, 0, -z, 0, x],
    ![0, 0, 0, 0, y, -x, 0],
    ![x * v, -x, 0, 0, w * t, 0, 0],
    ![y * v, -y, 0, 0, 0, w * t, 0],
    ![z * v, -z, 0, 0, 0, 0, w * t]]

/-- The four claimed invariants `v, w, s, r²`. -/
noncomputable def invariants : Fin 4 → MvPolynomial (Fin 7) ℝ :=
  ![v, w, t + u * v, x ^ 2 + y ^ 2 + z ^ 2 + 2 * w * t * u + v * w * u ^ 2]

/-- Each of the six vector fields annihilates each of the four invariants. -/
theorem main : ∀ i : Fin 6, ∀ j : Fin 4, act (fields i) (invariants j) = 0 := by
  sorry

end OMA.S_mo_295150
