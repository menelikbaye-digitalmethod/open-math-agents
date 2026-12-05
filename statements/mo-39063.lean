import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Data.Fintype.Prod

/-!
# A shorter quadratic block for maximal-pivot Jacobi iteration

Source: https://mathoverflow.net/questions/39063 (Denis Serre).
Credit: @diam5752. Mathematical argument and Lean formalization prepared with
ChatGPT/Codex (GPT-6 Astra Pro).

The source explicitly welcomes an improvement over the N-step quadratic
bound, where N = n(n-1)/2. This statement gives N-1 steps for every n >= 3,
under the source's simple-spectrum hypothesis. It includes a strict
improvement in the resulting guaranteed R-order, expressed by an explicit
double-exponential majorant. It does not determine the exact optimal order
or assert a one-step Q-order.

The trajectory contains genuine complex plane conjugations, exact pivot
annihilation, maximal-modulus pivot selection, and the standard small-angle
convention. Pivot ties are arbitrary. No convergence, diagonal-gap bound,
energy identity, or quadratic estimate is assumed. The first conjunct
ensures that every Hermitian initial matrix of size at least two admits
such a trajectory, including equal diagonal entries and zero pivots.

The source's separate n=3 assertion involving X^3-X-1 is not used. If read
as an exact R-order in the sense defined below, it is incompatible with
the bound proved here; no alternate exact order is claimed.
-/

noncomputable section

namespace OMA.S_mo_39063

open Matrix Finset Filter
open scoped Topology

section MatrixDefinitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The identity with the active block replaced by `[[c,s],[-star s,c]]`. -/
def givens (p q : ι) (c : ℝ) (s : ℂ) : Matrix ι ι ℂ :=
  fun i j => if j = p then (if i = p then c else if i = q then -star s else 0)
    else if j = q then (if i = p then s else if i = q then c else 0)
    else if i = j then 1 else 0

/-- One actual complex Jacobi conjugation. -/
def jacobi (A : Matrix ι ι ℂ) (p q : ι) (c : ℝ) (s : ℂ) : Matrix ι ι ℂ :=
  (givens p q c s)ᴴ * A * givens p q c s

/-- Squared off-diagonal Frobenius norm. -/
def offSq (A : Matrix ι ι ℂ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else ‖A i j‖ ^ 2

/-- The source's off-diagonal error. -/
def error (A : Matrix ι ι ℂ) : ℝ := Real.sqrt (offSq A)

end MatrixDefinitions

/-- An explicit sufficient R-order guarantee, including positivity of the
rate and of both constants in the double-exponential majorant. -/
def HasROrderAtLeast (e : ℕ → ℝ) (r : ℝ) : Prop :=
  1 < r ∧ ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∃ K : ℕ, ∀ k ≥ K, e k ≤ A * Real.exp (-B * r ^ k)

abbrev UpperPair (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

/-- Exact-arithmetic maximal-pivot Jacobi iteration with standard small-angle
rotations. Ties in the maximal pivot are unrestricted. -/
structure StandardJacobiTrajectory (n : ℕ) where
  matrix : ℕ → Matrix (Fin n) (Fin n) ℂ
  pivot : ℕ → UpperPair n
  cosine : ℕ → ℝ
  sine : ℕ → ℂ
  initial_hermitian : (matrix 0).IsHermitian
  cosine_pos : ∀ k, 0 < cosine k
  cosine_le_one : ∀ k, cosine k ≤ 1
  small_angle : ∀ k, ‖sine k‖ ≤ cosine k
  normalized : ∀ k, cosine k ^ 2 + ‖sine k‖ ^ 2 = 1
  update : ∀ k, matrix (k + 1) = jacobi (matrix k) (pivot k).1.1
    (pivot k).1.2 (cosine k) (sine k)
  annihilated : ∀ k, matrix (k + 1) (pivot k).1.1 (pivot k).1.2 = 0
  maximal : ∀ k i j, i ≠ j →
    ‖matrix k i j‖ ≤ ‖matrix k (pivot k).1.1 (pivot k).1.2‖

theorem main :
    (∀ n : ℕ, 2 ≤ n → ∀ A₀ : Matrix (Fin n) (Fin n) ℂ,
      A₀.IsHermitian → ∃ T : StandardJacobiTrajectory n, T.matrix 0 = A₀) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ T : StandardJacobiTrajectory n,
      (T.matrix 0).charpoly.Separable →
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
        error (T.matrix (k + (n.choose 2 - 1))) ≤ C * error (T.matrix k) ^ 2) ∧
      HasROrderAtLeast (fun k => error (T.matrix k))
        ((2 : ℝ) ^ ((n.choose 2 - 1 : ℕ) : ℝ)⁻¹) ∧
      (2 : ℝ) ^ (n.choose 2 : ℝ)⁻¹ < (2 : ℝ) ^ ((n.choose 2 - 1 : ℕ) : ℝ)⁻¹) := by
  sorry

end OMA.S_mo_39063
