import OMAStatements.S_mo_178347
import Mathlib

open scoped Matrix.Norms.L2Operator BigOperators

namespace MatrixPenalty

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

noncomputable def loss (X : Mat) : ℝ :=
  100 * (X 0 0 - 51/25)^2 + (X 1 1 - 1)^2 + (X 0 1)^2 + (X 1 0)^2

noncomputable def gap (X Y : Mat) : ℝ :=
  100 * (X 0 0 - Y 0 0)^2 + (X 1 1 - Y 1 1)^2 +
    (X 0 1 - Y 0 1)^2 + (X 1 0 - Y 1 0)^2

lemma gap_pos {X Y : Mat} (hne : X ≠ Y) : 0 < gap X Y := by
  by_contra h
  unfold gap at h
  have h00 := sq_nonneg (X 0 0 - Y 0 0)
  have h11 := sq_nonneg (X 1 1 - Y 1 1)
  have h01 := sq_nonneg (X 0 1 - Y 0 1)
  have h10 := sq_nonneg (X 1 0 - Y 1 0)
  have eq00 : X 0 0 = Y 0 0 :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have eq11 : X 1 1 = Y 1 1 :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have eq01 : X 0 1 = Y 0 1 :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have eq10 : X 1 0 = Y 1 0 :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  apply hne
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

lemma loss_strict : StrictConvexOn ℝ {X : Mat | X.PosDef} loss := by
  constructor
  · intro X hX Y hY a b ha hb hab
    change X.PosDef at hX
    change Y.PosDef at hY
    change (a • X + b • Y).PosDef
    by_cases h : a = 0
    · simpa [h, show b = 1 by linarith] using hY
    exact (hX.smul (lt_of_le_of_ne ha (Ne.symm h))).add_posSemidef (hY.posSemidef.smul hb)
  · intro X hX Y hY hne a b ha hb hab
    have hgap := mul_pos (mul_pos ha hb) (gap_pos hne)
    change loss (a • X + b • Y) < a * loss X + b * loss Y
    have he : loss (a • X + b • Y) =
        a * loss X + b * loss Y - (a*b)*gap X Y := by
      have h : b = 1 - a := by linarith
      simp [loss, gap, h, Matrix.add_apply, Matrix.smul_apply]
      ring
    rw [he]
    linarith

lemma entry_bound (Y : Mat) : |Y 0 0| ≤ ‖Y‖ := by
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let z := (EuclideanSpace.equiv (Fin 2) ℝ).symm (Y.mulVec e)
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single]
  have hz : ‖z‖ ≤ ‖Y‖ := by
    simpa only [he, mul_one] using Y.l2_opNorm_mulVec e
  have hx : z 0 = Y 0 0 := by
    simp [z, e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h := PiLp.norm_apply_le z 0
  change ‖z 0‖ ≤ ‖z‖ at h
  rw [hx, Real.norm_eq_abs] at h
  exact h.trans hz

end MatrixPenalty

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178347.main) := by
  open MatrixPenalty in
  intro h
  let X₁ : Mat := Matrix.diagonal ![204/101, 1/2]
  let X₂ : Mat := Matrix.diagonal ![2, 1]
  have h₁ : X₁.PosDef := by
    apply Matrix.posDef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num
  have h₂ : X₂.PosDef := by
    apply Matrix.posDef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num
  have hnorm₂ : ‖X₂‖ ≤ 2 := by
    rw [show X₂ = Matrix.diagonal ![(2 : ℝ), 1] from rfl, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    fin_cases i <;> norm_num [Real.norm_eq_abs]
  have hfrob (Y : Mat) :
      loss X₁ + ∑ i, ∑ j, X₁ i j ^ 2 ≤ loss Y + ∑ i, ∑ j, Y i j ^ 2 := by
    norm_num [loss, X₁, Fin.sum_univ_two]
    nlinarith [sq_nonneg (Y 0 0 - 204/101), sq_nonneg (Y 1 1 - 1/2),
      sq_nonneg (Y 0 1), sq_nonneg (Y 1 0)]
  have hop (Y : Mat) : loss X₂ + (2 : ℕ) * ‖X₂‖ ^ 2 ≤ loss Y + (2 : ℕ) * ‖Y‖ ^ 2 := by
    have hentry := pow_le_pow_left₀ (abs_nonneg _) (entry_bound Y) 2
    rw [sq_abs] at hentry
    have hsq := pow_le_pow_left₀ (norm_nonneg X₂) hnorm₂ 2
    norm_num [loss, X₂] at hsq ⊢
    nlinarith [sq_nonneg (Y 0 0 - 2), sq_nonneg (Y 1 1 - 1),
      sq_nonneg (Y 0 1), sq_nonneg (Y 1 0)]
  have hbad := h 2 loss loss_strict X₁ X₂ h₁ h₂ (fun Y _ => hfrob Y) (fun Y _ => hop Y)
  norm_num [loss, X₁, X₂] at hbad