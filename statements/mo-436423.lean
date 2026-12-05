import Mathlib

/-!
# Can two eigenfunctions be almost linearly dependent in a region?

Source: https://mathoverflow.net/questions/436423
Credit: Sudharsan Rajendiran

For the Schrödinger operator `H = -d²/dx² + |x| ^ a` on `ℝ`, let `φ_n` be the `L²`-normalized
eigenfunctions. Each is odd or even, so `∫_0^∞ φ_n ^ 2 = 1/2` and by Cauchy-Schwarz
`|∫_0^∞ φ_n φ_m| ≤ 1/2`. The asker asks whether `1/2` is the supremum over pairs with distinct
eigenvalues, and says they are trying to prove this for `a = 1/2` (where the spectral gaps tend
to zero), suggesting that consecutive eigenfunctions become almost linearly dependent on the half
line. We state this suggested direction for `a = 1/2`.

Formalization conventions:
* An eigenfunction with eigenvalue `E` is a real `C²` function `φ` with
  `-φ'' x + |x| ^ (1/2) * φ x = E * φ x` for all `x` and `∫ φ ^ 2 = 1` (the Bochner integral is `0`
  for non-integrable functions, so this also forces `φ ∈ L²`). Real eigenfunctions suffice since
  the eigenvalues are simple and the operator is real.
* The claim: for every `ε > 0` there are eigenfunctions `φ, ψ` with distinct eigenvalues and
  `|∫_0^∞ φ ψ| > 1/2 - ε`.
-/

namespace OMA.S_mo_436423

/-- `φ` is an `L²`-normalized eigenfunction of `-d²/dx² + |x| ^ (1/2)` with eigenvalue `E`. -/
def IsNormEigen (φ : ℝ → ℝ) (E : ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧
  (∀ x : ℝ, -iteratedDeriv 2 φ x + Real.sqrt |x| * φ x = E * φ x) ∧
  ∫ x, φ x ^ 2 = 1

theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ (φ ψ : ℝ → ℝ) (E₁ E₂ : ℝ), E₁ ≠ E₂ ∧ IsNormEigen φ E₁ ∧
      IsNormEigen ψ E₂ ∧ 1 / 2 - ε < |∫ x in Set.Ioi (0 : ℝ), φ x * ψ x| := by
  sorry

end OMA.S_mo_436423
