import OMAStatements.S_mo_281419
import Mathlib

open OMA.S_mo_281419 Matrix

namespace MO281419Aux

/-- Observe only the first coordinate. -/
def H0 : Matrix (Fin 1) (Fin 2) ℝ := fun _ j => if j = 0 then 1 else 0

/-- Invariant: the off-diagonal entries vanish and the unobserved variance grows by one per step. -/
theorem step_inv (P : Matrix (Fin 2) (Fin 2) ℝ) (h01 : P 0 1 = 0) (h10 : P 1 0 = 0) :
    kalmanStep 1 1 H0 1 P 0 1 = 0 ∧ kalmanStep 1 1 H0 1 P 1 0 = 0 ∧
      kalmanStep 1 1 H0 1 P 1 1 = P 1 1 + 1 := by
  unfold kalmanStep
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.transpose_one]
  set X := (1 + H0 * (P + 1) * H0ᵀ)⁻¹
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Fin.sum_univ_two,
      H0, Matrix.transpose_apply, h01, h10]

theorem iter_inv (P₀ : Matrix (Fin 2) (Fin 2) ℝ) (h01 : P₀ 0 1 = 0) (h10 : P₀ 1 0 = 0) (t : ℕ) :
    (kalmanStep 1 1 H0 1)^[t] P₀ 0 1 = 0 ∧ (kalmanStep 1 1 H0 1)^[t] P₀ 1 0 = 0 ∧
      (kalmanStep 1 1 H0 1)^[t] P₀ 1 1 = P₀ 1 1 + t := by
  induction t with
  | zero => simp [h01, h10]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨a, b, c⟩ := step_inv _ ih.1 ih.2.1
    refine ⟨a, b, ?_⟩
    rw [c, ih.2.2]
    push_cast
    ring

end MO281419Aux

open MO281419Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281419.main) := by
  intro h
  have hF : ∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) *ᵥ v = μ • v → ‖μ‖ ≤ 1 := by
    intro μ v hv he
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec] at he
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have := congrFun he i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    have hμ : μ = 1 := by
      have h1 : (μ - 1) * v i = 0 := by rw [sub_mul, ← this]; ring
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact sub_eq_zero.mp h2
      · exact absurd h2 hi
    simp [hμ]
  obtain ⟨P, _, hP⟩ := h 2 1 1 1 H0 1 1 Matrix.PosDef.one Matrix.PosDef.one Matrix.PosDef.one hF
  have hc : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1 :=
    (continuous_apply 1).comp (continuous_apply 1)
  have h1 := (hc.tendsto P).comp hP
  have h2 : Filter.Tendsto (fun t : ℕ => (kalmanStep 1 1 H0 1)^[t] (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1)
      Filter.atTop Filter.atTop := by
    have e : (fun t : ℕ => (kalmanStep 1 1 H0 1)^[t] (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1) =
        fun t : ℕ => (1 : ℝ) + t := by
      funext t
      rw [(iter_inv 1 (by simp) (by simp) t).2.2]
      simp
    rw [e]
    exact Filter.tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact not_tendsto_nhds_of_tendsto_atTop h2 _ h1
