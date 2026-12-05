import Mathlib

/-!
# Almost commuting positive matrices and the polar factor of their product

Source: https://mathoverflow.net/questions/409175/ (Afham).

For positive definite complex matrices X,Y, write A = X Y = W P with W unitary
and P positive definite. Does a small commutator [X,Y] force W to be close
to the identity or a Hermitian generator H, with exp(iH) = W, to be small?
The question also proposes [X,Y] → 0 ⇒ [A,A*] → 0 ⇒ W → I.

Both implications fail in dimension two. Convergence below is ordinary matrix
convergence, equivalently convergence in any norm on this finite-dimensional
complex space. The first family has a fixed nonidentity unitary polar factor
and both commutators tend to zero. For this family every choice of logarithms
fails to tend to zero, and an explicit Hermitian generator exists. The second
family refutes the first implication. In dimension two we also identify the
unitary polar factor and the coefficient in its principal Hermitian generator.
A three-dimensional example rules out proportionality for every generator.
-/

namespace OMA.S_mo_409175

open Matrix Filter Topology
open scoped ComplexOrder

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

def matrixComm (A B : M) : M := A * B - B * A

def normalComm (A : M) : M := matrixComm A Aᴴ

/-- Right polar decomposition of an invertible complex matrix. -/
def IsPolarFactor (W A : M) : Prop :=
  W ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ ∃ P : M, P.PosDef ∧ A = W * P

/-- Closed polar and logarithm formulas in dimension two. The bound on the angle and
the square identity locate the Hermitian generator's spectrum in (-π/2, π/2). -/
def TwoDimensionalFormula : Prop :=
  ∀ (X Y : M), X.PosDef → Y.PosDef →
    let A := X * Y
    let C := matrixComm X Y
    let t := A.trace.re
    let s := Real.sqrt C.det.re
    let a := Real.arctan (s / t)
    let W := (Real.sqrt (t^2 + s^2))⁻¹ • (t • (1 : M) + C)
    let H := (-Complex.I) • ((a / s) • C)
    0 < t ∧ 0 ≤ s ∧ IsPolarFactor W A ∧ H.IsHermitian ∧ NormedSpace.exp (Complex.I • H) = W ∧
      H * H = a ^ 2 • (1 : M) ∧ 0 ≤ a ∧ a < Real.pi/2 ∧
      (s = 0 → C = 0 ∧ W = 1 ∧ H = 0)

/-- Even allowing a complex coefficient, no multiple of the commutator generates
the polar factor of this product of positive definite three-dimensional matrices. -/
def ThreeDimensionalFailure : Prop :=
  ∃ X Y W P : Matrix (Fin 3) (Fin 3) ℂ,
    X.PosDef ∧ Y.PosDef ∧ W ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧ P.PosDef ∧
    X * Y = W * P ∧ ∀ z : ℂ, NormedSpace.exp (Complex.I • (z • (X * Y - Y * X))) ≠ W

theorem main :
    (∃ (X Y : ℕ → M) (W : M), W ≠ 1 ∧
      (∀ n, (X n).PosDef ∧ (Y n).PosDef ∧ IsPolarFactor W (X n * Y n)) ∧
      Tendsto (fun n => matrixComm (X n) (Y n)) atTop (𝓝 0) ∧
      Tendsto (fun n => normalComm (X n * Y n)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun _ : ℕ => W) atTop (𝓝 1) ∧
      (∃ H₀ : M, H₀.IsHermitian ∧ NormedSpace.exp (Complex.I • H₀) = W) ∧
      ∀ H : ℕ → M, (∀ n, NormedSpace.exp (Complex.I • H n) = W) →
        ¬ Tendsto H atTop (𝓝 0)) ∧
    (∃ X Y : ℕ → M, (∀ n, (X n).PosDef ∧ (Y n).PosDef) ∧
      Tendsto (fun n => matrixComm (X n) (Y n)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n => normalComm (X n * Y n)) atTop (𝓝 0)) ∧
    TwoDimensionalFormula ∧ ThreeDimensionalFailure := by
  sorry

end OMA.S_mo_409175
