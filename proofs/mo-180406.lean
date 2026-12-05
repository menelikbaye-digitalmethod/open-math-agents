import OMAStatements.S_mo_180406

open Matrix
open scoped Matrix.Norms.Frobenius

theorem OMA.solution : type_of% @OMA.S_mo_180406.main := by
  intro n k S hn _ hS _
  let G := S * S.transpose
  let R := S.transpose * G⁻¹
  have hG : G.rank = n := (Matrix.rank_self_mul_transpose S).trans hS
  have hsurj : Function.Surjective G.mulVec := by
    change Function.Surjective G.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    simpa [Matrix.rank, Module.finrank_pi] using hG
  have hright : S * R = 1 := by
    change S * (S.transpose * G⁻¹) = _
    rw [← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).1
      (Matrix.mulVec_surjective_iff_isUnit.1 hsurj))
  have hR : R ≠ 0 := by
    intro h
    rw [h, Matrix.mul_zero] at hright
    have he := congrFun (congrFun hright (⟨0, hn⟩ : Fin n)) (⟨0, hn⟩ : Fin n)
    simp at he
  have hp : 0 < ‖R‖ := norm_pos_iff.mpr hR
  refine ⟨inv_pos.mpr hp, ?_⟩
  intro m A _ _
  change ‖R‖⁻¹ * ‖A‖ ≤ ‖A * S‖ ∧ _
  constructor
  · rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hp]
    have h := Matrix.frobenius_norm_mul (A * S) R
    simpa only [Matrix.mul_assoc, hright, Matrix.mul_one] using h
  · simpa only [mul_comm ‖S‖ ‖A‖] using Matrix.frobenius_norm_mul A S
