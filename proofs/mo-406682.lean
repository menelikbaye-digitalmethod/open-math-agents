-- Adapted from lefttosolve2/open-math-agents#91192 (Apache-2.0); modified.
import OMAStatements.S_mo_406682
import Mathlib

open OMA.S_mo_406682

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406682.main) := by
  intro h
  have hinj : Function.Injective
      (![((0:ℝ), (0:ℝ)), (2, 0), (0, 2)] : Fin 3 → ℝ × ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; simp [Prod.ext_iff] at hij)
  obtain ⟨a, ⟨i, j, hij, hne⟩, hz⟩ :=
    h 3 le_rfl ![((0:ℝ), (0:ℝ)), (2, 0), (0, 2)] hinj
  have h1 := hz 0 1 (by decide)
  have h2 := hz 0 2 (by decide)
  have h3 := hz 1 2 (by decide)
  simp [polyEval, mid, Finset.sum_range_succ] at h1 h2 h3
  have hij' : i + j ≤ 1 := by simpa using hij
  have hi : i ≤ 1 := by omega
  have hj : j ≤ 1 := by omega
  interval_cases i <;> interval_cases j <;>
    first
    | omega
    | exact hne (by linarith)
