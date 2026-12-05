import Mathlib

/-!
# Does the product of principal sines between subspaces satisfy the triangle inequality?

Source: Helmholz, https://mathoverflow.net/questions/149200 (2013, CC BY-SA).

Question: for `X, Y, Z ∈ ℝ^{N×d}` of rank `d`, `d < N`, does the product of the principal sines
satisfy `∏ sin θ_i(X, Y) ≤ ∏ sin θ_i(X, Z) + ∏ sin θ_i(Z, Y)`? (It holds for `d = 1`.)

`main` states the answer: on `ℝ^n` with `d`-dimensional subspaces, the inequality holds for all
triples exactly when `d ≤ 1` or `n < 2d`. In particular it fails whenever `2 ≤ d` and `2d ≤ n`.

Conventions (those of the merged statement `mo-187427`, credit @connoranderson, of the related
question by Jiaji Huang):
* A `d`-dimensional subspace is given by an orthonormal frame `U : ℝ^{n×d}`, `Uᵀ U = 1`; the
  principal sines do not depend on the chosen frames, and every subspace has one.
* For frames `U, V`, the cosines of the principal angles are the singular values of `Uᵀ V`, so
  `∏ sin θ_i(U, V) = sqrt (det (1 - (Uᵀ V)(Vᵀ U)))`, which is `gap U V`.
-/
namespace OMA.S_mo_149200
open Matrix
abbrev Rect (n d : ℕ) := Matrix (Fin n) (Fin d) ℝ
def frame {n d} (U : Rect n d) : Prop := Uᵀ*U=1
noncomputable def gap {n d} (U V : Rect n d) : ℝ :=
  Real.sqrt (1-(Uᵀ*V)*(Vᵀ*U)).det
def apart {n d} (U V : Rect n d) : Prop :=
  Disjoint (LinearMap.range U.mulVecLin) (LinearMap.range V.mulVecLin)
def triangle (n d : ℕ) : Prop := ∀ U V W : Rect n d,
  frame U → frame V → frame W → gap U W ≤ gap U V+gap V W

/-- The triangle inequality for the product of principal sines holds on all `d`-dimensional
subspaces of `ℝ^n` exactly when `d ≤ 1` or `n < 2d`. -/
theorem main : ∀ n d : ℕ, triangle n d ↔ d ≤ 1 ∨ n < 2 * d := by
  sorry

end OMA.S_mo_149200
