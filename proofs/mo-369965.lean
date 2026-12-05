import OMAStatements.S_mo_369965
import Mathlib

open OMA.S_mo_369965

namespace OMA.P_mo_369965

variable {D Ω : Type*} [PseudoMetricSpace D]
variable (n : ℕ)
variable (X : Fin (n + 1) → Ω → D) (Y : Fin n → Ω → D)

theorem pointwise_detour_lower_bound (ω : Ω) :
    totalDirectDistance n X ω ≤ totalDetourDistance n X Y ω := by
  unfold totalDirectDistance totalDetourDistance
  apply Finset.sum_le_sum
  intro i hi
  exact dist_triangle _ _ _

theorem direct_policy_exact (ω : Ω) :
    totalDetourDistance n X
      (fun i ω => X (Fin.castSucc i) ω) ω = totalDirectDistance n X ω := by
  simp [totalDetourDistance, totalDirectDistance]

variable [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)

theorem expected_distance_lower_bound :
    (∫⁻ ω, ENNReal.ofReal (totalDirectDistance n X ω) ∂μ) ≤
      (∫⁻ ω, ENNReal.ofReal (totalDetourDistance n X Y ω) ∂μ) := by
  apply MeasureTheory.lintegral_mono
  intro ω
  exact ENNReal.ofReal_le_ofReal (pointwise_detour_lower_bound n X Y ω)

theorem expected_distance_attainable :
    (∫⁻ ω, ENNReal.ofReal
      (totalDetourDistance n X (fun i ω => X (Fin.castSucc i) ω) ω) ∂μ) =
      (∫⁻ ω, ENNReal.ofReal (totalDirectDistance n X ω) ∂μ) := by
  simp only [direct_policy_exact]


end OMA.P_mo_369965

theorem OMA.solution : type_of% @OMA.S_mo_369965.main := by
  intro D instD Ω instΩ μ n X v t hv ht
  constructor
  · intro Y hAdm
    exact OMA.P_mo_369965.expected_distance_lower_bound n X Y μ
  · refine ⟨(fun i ω => X (Fin.castSucc i) ω), ?_, ?_⟩
    · intro i ω
      rw [dist_self]
      exact mul_nonneg hv.le ht.le
    · exact OMA.P_mo_369965.expected_distance_attainable n X μ
