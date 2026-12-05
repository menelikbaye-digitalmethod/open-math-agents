import OMAStatements.S_mo_491382
import Mathlib

open OMA.S_mo_491382

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491382.main) := by
  intro H
  have l0 : lattice 0 := ⟨0, 0, by norm_num⟩
  have l1 : lattice 1 := ⟨1, 0, by norm_num⟩
  have lI : lattice (1 + Complex.I) := ⟨1, 1, by norm_num⟩
  obtain ⟨g, h, hg, _, _, period, unitcol⟩ := H (1, 0) (1 + Complex.I, 0) l1 l0 lI l0 (by simp) 1 0 (by simp)
  have bound (z : ℂ) : ‖deriv g z‖ ≤ 1 := by
    nlinarith [unitcol z, sq_nonneg (‖deriv h z‖), norm_nonneg (deriv g z)]
  have lip : ‖g Complex.I - g 0‖ ≤ 1 * ‖Complex.I - 0‖ := by
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hg x).hasDerivAt.hasDerivWithinAt)
      (fun x _ => bound x) convex_univ (by trivial) (by trivial)
  have pe := (period 0).1
  simp at pe
  rw [pe] at lip
  simp at lip
  have hn := Complex.sq_norm (1 + Complex.I)
  norm_num [Complex.normSq_apply] at hn
  nlinarith [norm_nonneg (1 + Complex.I)]
