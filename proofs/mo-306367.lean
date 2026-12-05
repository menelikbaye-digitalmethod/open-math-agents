import OMAStatements.S_mo_306367
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306367.main) := by
  intro H
  let F (q : ℝ × ℝ) := q.2 ^ 2 / (1 + q.1 ^ 2 * q.2 ^ 2)
  have v (x w : ℝ) : deriv (fun w => F (x, w)) w = 2 * w / (1 + x ^ 2 * w ^ 2) ^ 2 := by
    rw [((hasDerivAt_pow 2 w).fun_div (((hasDerivAt_pow 2 w).const_mul (x ^ 2)).const_add 1) (by positivity)).deriv]; field_simp; ring
  have s : ContDiff ℝ (⊤ : ℕ∞) F := by fun_prop (disch := intro; positivity)
  have := H F s (fun ⟨x, w⟩ => ⟨fun h => ?_, fun (h : w = 0) => ?_⟩) (fun x w => by rw [v]; simp [show 1 + x ^ 2 * w ^ 2 ≠ 0 by positivity])
  · obtain ⟨A, -, h⟩ := this
    obtain ⟨w, -, hw⟩ := h id contDiff_id 2
    have := (hw 1 (by norm_num)).2
    simp [F] at this
    field_simp at this; nlinarith
  · have := ((h ▸ (s.differentiable (by simp)).differentiableAt.hasFDerivAt : HasFDerivAt F 0 (x, w)).comp_hasDerivAt w ((hasDerivAt_const w x).prodMk (hasDerivAt_id w))).deriv
    simp only [Function.comp_def, id] at this; rw [v] at this
    simpa [show 1 + x ^ 2 * w ^ 2 ≠ 0 by positivity] using this
  · subst h; exact IsLocalMin.fderiv_eq_zero (.of_forall fun q => by simp [F]; positivity)
