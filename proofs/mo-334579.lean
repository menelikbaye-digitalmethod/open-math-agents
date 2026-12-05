import OMAStatements.S_mo_334579
import Mathlib

open OMA.S_mo_334579 in
theorem OMA.solution : type_of% @OMA.S_mo_334579.main := by
  intro a0 a1 b0 b1 c0 c1 N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have P1 : ∀ (t u v : ℝ), 0 ≤ t → t ≤ 1 → 0 ≤ u → 0 ≤ v → u + v ≤ 1 →
      ‖triangle a0 a1 b0 b1 c0 c1 t u v‖ = 1 →
      ∃ k : ℕ, k ≤ N ∧ |(k:ℝ)/(N:ℝ)-t| ≤ 1/(N:ℝ) ∧
        OMA.S_mo_334579.residual a0 a1 b0 b1 c0 c1 ((k:ℝ)/(N:ℝ)) u v ≤ budget a0 a1 b0 b1 c0 c1 /(N:ℝ) := by
    intro t u v ht0 ht1 hu hv huv hn
    set k := ⌊t * N⌋₊ with hk
    have hk1 : (k : ℝ) ≤ t * N := Nat.floor_le (by positivity)
    have hk2 : t * N < k + 1 := Nat.lt_floor_add_one _
    have hkN : k ≤ N := by
      have : (k : ℝ) ≤ N := by nlinarith
      exact_mod_cast this
    have hclose : |(k:ℝ)/(N:ℝ)-t| ≤ 1/(N:ℝ) := by
      have e : (k:ℝ)/N - t = ((k:ℝ) - t*N)/N := by field_simp
      rw [e, abs_div, abs_of_pos hNpos]
      apply div_le_div_of_nonneg_right _ hNpos.le
      rw [abs_le]
      constructor <;> linarith
    refine ⟨k, hkN, hclose, ?_⟩
    have hdiff : triangle a0 a1 b0 b1 c0 c1 ((k:ℝ)/(N:ℝ)) u v - triangle a0 a1 b0 b1 c0 c1 t u v
        = ((k:ℝ)/(N:ℝ) - t) • ((1-u-v) • (a1-a0) + u • (b1-b0) + v • (c1-c0)) := by
      simp only [triangle, move]
      module
    have hw : 0 ≤ 1 - u - v := by linarith
    have hbound : ‖(1-u-v) • (a1-a0) + u • (b1-b0) + v • (c1-c0)‖ ≤ budget a0 a1 b0 b1 c0 c1 := by
      unfold budget
      refine (norm_add₃_le).trans ?_
      rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hw, Real.norm_of_nonneg hu,
        Real.norm_of_nonneg hv]
      have h1 := norm_nonneg (a1 - a0)
      have h2 := norm_nonneg (b1 - b0)
      have h3 := norm_nonneg (c1 - c0)
      have e1 : 1 - u - v ≤ 1 := by linarith
      have e2 : u ≤ 1 := by linarith
      have e3 : v ≤ 1 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right e1 h1, mul_le_mul_of_nonneg_right e2 h2,
        mul_le_mul_of_nonneg_right e3 h3]
    unfold OMA.S_mo_334579.residual
    rw [← hn]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    calc |(k:ℝ)/(N:ℝ) - t| * ‖(1-u-v) • (a1-a0) + u • (b1-b0) + v • (c1-c0)‖
        ≤ (1 / (N:ℝ)) * budget a0 a1 b0 b1 c0 c1 :=
          mul_le_mul hclose hbound (norm_nonneg _) (by positivity)
      _ = budget a0 a1 b0 b1 c0 c1 / (N:ℝ) := by ring
  refine ⟨P1, ?_⟩
  rintro hall ⟨t, u, v, ht0, ht1, hu, hv, huv, hn⟩
  obtain ⟨k, hk, -, hres⟩ := P1 t u v ht0 ht1 hu hv huv hn
  exact absurd hres (not_le.2 (hall k hk u v hu hv huv))
