import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Topology.Algebra.InfiniteSum.Group

namespace OMA.S_arxiv_2408_08178

def HasMatrixCoefficientProperty (K : Type) [Field K] [Algebra ℚ K]
    (logarithmValue : K → Prop) : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) K),
    (∀ i j, logarithmValue (M i j)) → M.det = 0 →
      ∃ w v : Fin n → ℚ, w ≠ 0 ∧ v ≠ 0 ∧
        (∑ i : Fin n, ∑ j : Fin n,
          algebraMap ℚ K (w i) * M i j * algebraMap ℚ K (v j)) = 0

noncomputable def principalUnitLog (p : ℕ) [Fact p.Prime] (u : ℂ_[p]) : ℂ_[p] :=
  ∑' j : ℕ, (-1 : ℂ_[p]) ^ j * (u - 1) ^ (j + 1) / ((j + 1 : ℕ) : ℂ_[p])

/-- Normalize a power of the algebraic input to a principal unit. -/
def IsPadicLogValue (p : ℕ) [Fact p.Prime] (y : ℂ_[p]) : Prop :=
  ∃ (x : ℂ_[p]) (m : ℕ) (a : ℤ), x ≠ 0 ∧ IsAlgebraic ℚ x ∧ 0 < m ∧
    let u := x ^ m / (p : ℂ_[p]) ^ a
    ‖u - 1‖ < 1 ∧ y = principalUnitLog p u / (m : ℂ_[p])

/-- Both the complex and p-adic versions of the Matrix Coefficient Conjecture. -/
theorem main :
    HasMatrixCoefficientProperty ℂ (fun z => IsAlgebraic ℚ (Complex.exp z)) ∧
    (∀ (p : ℕ) [Fact p.Prime], HasMatrixCoefficientProperty ℂ_[p] (IsPadicLogValue p)) := by
  sorry

end OMA.S_arxiv_2408_08178
