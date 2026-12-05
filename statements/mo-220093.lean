import Mathlib

open Filter
open scoped Topology

namespace OMA.S_mo_220093

abbrev IntegerMatrices (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℤ

/-- Count the elements whose entries are all bounded in absolute value by b. -/
noncomputable def matrixCount {n : ℕ} (G : Subgroup (IntegerMatrices n)) (b : ℕ) : ℕ :=
  Set.ncard {g : G | ∀ i j : Fin n, |((g : IntegerMatrices n) : Matrix (Fin n) (Fin n) ℤ) i j| ≤ (b : ℤ)}

/-- MathOverflow 220093. Does the logarithmic rate of growth of the
entry-bounded count converge for every finitely generated integer matrix
group? -/
theorem main :
    ∀ (n : ℕ), 0 < n → ∀ G : Subgroup (IntegerMatrices n), G.FG →
      ∃ a : ℝ,
        Tendsto (fun b : ℕ => Real.log (matrixCount G b : ℝ) / Real.log (b : ℝ)) atTop (𝓝 a) := by
  sorry

end OMA.S_mo_220093
