import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace OMA.S_mo_373616

noncomputable def frobeniusNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2)

noncomputable def spectralNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖

def diagRect (m n : ℕ) (σ : Fin (min m n) → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if h : (i : ℕ) = (j : ℕ) then σ ⟨i.1, lt_min i.2 (h ▸ j.2)⟩ else 0

def truncDiag (m n r : ℕ) (σ : Fin (min m n) → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  diagRect m n (fun i => if (i : ℕ) < r then σ i else 0)

theorem main :
    ∀ (m n r : ℕ) (A E : Matrix (Fin m) (Fin n) ℝ)
      (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
      (σ : Fin (min m n) → ℝ),
      A.rank ≤ r →
      U.transpose * U = 1 →
      V.transpose * V = 1 →
      (∀ i, 0 ≤ σ i) →
      Antitone σ →
      A + E = U * diagRect m n σ * V.transpose →
      frobeniusNorm (A - U * truncDiag m n r σ * V.transpose) ≤
        2 * Real.sqrt (2 * (r : ℝ)) * spectralNorm E := by
  sorry

end OMA.S_mo_373616
