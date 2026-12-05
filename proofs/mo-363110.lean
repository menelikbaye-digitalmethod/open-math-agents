import OMAStatements.S_mo_363110
import Mathlib
open Filter Topology
open scoped Manifold ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363110.main) := by
  intro H
  have d := ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).hasFDerivAt.fderiv
  simp at d
  have b : fderiv ℝ (fun x : ℝ => x*x) 0 = 0 := d
  have q := (H ℝ ℝ ℝ (fun x => x * x) 0 (1 : ℝ) (contMDiff_iff_contDiff.mpr (by fun_prop)) (by norm_num) (by rw [mfderiv_eq_fderiv,b]; rfl) id (contMDiffAt_iff_contDiffAt.mpr contDiffAt_id) (Eventually.of_forall (fun x hx => by simpa using hx))).2
  rw [mfderiv_eq_fderiv, fderiv_id] at q
  exact one_ne_zero (show (1 : ℝ) = 0 from q)
