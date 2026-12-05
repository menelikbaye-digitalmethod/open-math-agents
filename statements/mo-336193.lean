import Mathlib

/-!
Flatness equivalence for a connection split by a Hermitian metric.

Source: https://mathoverflow.net/questions/336193

For a connection `D` on a complex vector bundle with Hermitian metric `H`, write
`D = D_H + φ`, where `D_H` is unitary and `φ` is a Hermitian endomorphism-valued
one-form. The question asks for the equivalence between `F_D = 0` and the two
equations `F_H + [φ, φ] = 0` and `D_H φ = 0`.

Formalization notes
* The equations are local and tensorial. In a real coordinate chart with a local
  orthonormal bundle frame, `A i` is the connection matrix on the `i`th coordinate
  vector. The chart domain is an arbitrary open set and all dimensions and ranks
  are included. Conversely every such matrix one-form is a connection matrix on
  a trivial Hermitian bundle over its chart domain.
* The unitary and Hermitian coefficients are the skew-Hermitian and Hermitian
  parts of `A i`. The exterior derivative uses real directional derivatives in
  the coordinate directions. `ContDiffOn ℝ ∞` expresses smoothness on the chart.
* The source discussion identifies `[φ, φ]` with the wedge square `φ ∧ φ`,
  whose `i,j` coefficient is the commutator of `φ i` and `φ j`. See
  https://mathoverflow.net/questions/336193#comment-840233. The induced exterior covariant derivative
  is `dφ + Aᵘ ∧ φ + φ ∧ Aᵘ`.
* `main` expresses vanishing by requiring every matrix coefficient to be zero
  at every point of the chart. A disproof would give a connection for which one
  side of the stated equivalence holds and the other fails.
-/

open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace OMA.S_mo_336193

abbrev Coordinates (d : ℕ) := Fin d → ℝ

abbrev Coefficients (d n : ℕ) := Fin d → Coordinates d → Matrix (Fin n) (Fin n) ℂ

noncomputable def unitaryPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℝ) • (M - Mᴴ)

noncomputable def hermitianPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℝ) • (M + Mᴴ)

def matrixCommutator {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  M * N - N * M

noncomputable def exteriorDerivative {d n : ℕ} (U : Set (Coordinates d))
    (A : Coefficients d n) (x : Coordinates d) (i j : Fin d) : Matrix (Fin n) (Fin n) ℂ :=
  fderivWithin ℝ (A j) U x (Pi.single i 1) - fderivWithin ℝ (A i) U x (Pi.single j 1)

noncomputable def curvature {d n : ℕ} (U : Set (Coordinates d))
    (A : Coefficients d n) (x : Coordinates d) (i j : Fin d) : Matrix (Fin n) (Fin n) ℂ :=
  exteriorDerivative U A x i j + matrixCommutator (A i x) (A j x)

noncomputable def covariantExteriorDerivative {d n : ℕ} (U : Set (Coordinates d))
    (B φ : Coefficients d n) (x : Coordinates d) (i j : Fin d) : Matrix (Fin n) (Fin n) ℂ :=
  exteriorDerivative U φ x i j + matrixCommutator (B i x) (φ j x) + matrixCommutator (φ i x) (B j x)

theorem main : ∀ (d n : ℕ) (U : Set (Coordinates d)), IsOpen U →
    ∀ (A : Coefficients d n), (∀ i, ContDiffOn ℝ ∞ (A i) U) →
    let B : Coefficients d n := fun i x => unitaryPart (A i x)
    let φ : Coefficients d n := fun i x => hermitianPart (A i x)
    (∀ x ∈ U, ∀ i j, curvature U A x i j = 0) ↔
      (∀ x ∈ U, ∀ i j, curvature U B x i j + matrixCommutator (φ i x) (φ j x) = 0) ∧
      (∀ x ∈ U, ∀ i j, covariantExteriorDerivative U B φ x i j = 0) := by
  sorry

end OMA.S_mo_336193
