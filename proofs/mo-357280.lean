import OMAStatements.S_mo_357280
import Mathlib

open OMA.S_mo_357280
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_357280.main := by
  intro d hd p hp hfin
  dsimp only
  letI : Fact (1 ≤ p) := ⟨le_trans (by norm_num : (1 : ℝ≥0∞) ≤ 2) hp.le⟩
  intro T
  let I : SeqSpace 2 →ₗ[ℂ] SeqSpace p := {
    toFun := fun x => ⟨x, (lp.memℓp x).of_exponent_ge hp.le⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have h2p : (2 : ℝ) < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hfin.ne).mpr hp
  have split (x : ℝ) (hx : 0 ≤ x) : x ^ p.toReal = x ^ (2 : ℝ) * x ^ (p.toReal - 2) := by
    by_cases hz : x = 0
    · simp [hz, Real.zero_rpow (by linarith : p.toReal ≠ 0)]
    · rw [← Real.rpow_add (lt_of_le_of_ne hx (Ne.symm hz))]; congr 1; ring
  have contract (x : SeqSpace 2) : ‖I x‖ ≤ ‖x‖ := by
    apply lp.norm_le_of_forall_sum_le (by linarith) (norm_nonneg x)
    intro s
    change ∑ i ∈ s, ‖x i‖ ^ p.toReal ≤ ‖x‖ ^ p.toReal
    calc
      _ ≤ ∑ i ∈ s, ‖x i‖ ^ (2 : ℝ) * ‖x‖ ^ (p.toReal - 2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [split _ (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (lp.norm_apply_le_norm (by norm_num) x i) (by linarith)) (Real.rpow_nonneg (norm_nonneg _) _)
      _ = (∑ i ∈ s, ‖x i‖ ^ (2 : ℝ)) * ‖x‖ ^ (p.toReal - 2) := (Finset.sum_mul ..).symm
      _ ≤ ‖x‖ ^ (2 : ℝ) * ‖x‖ ^ (p.toReal - 2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
        simpa using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x s
      _ = _ := (split _ (norm_nonneg _)).symm
  let S := (I.comp T.toLinearMap).mkContinuous ‖T‖ (fun f => (contract (T f)).trans (T.le_opNorm f))
  exact ⟨S, fun _ _ => rfl, S.opNorm_le_bound (norm_nonneg T) (fun f => (contract (T f)).trans (T.le_opNorm f))⟩
