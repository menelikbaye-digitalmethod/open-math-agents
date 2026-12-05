import OMAStatements.S_mo_365696

-- Problem: Riesz-Thorin interpolation theorem
-- Upstream: formal-conjectures statements/mo-365696.lean:0 (declaration OMA.S_mo_365696.main)
-- Credit: @MattPrig
-- Disproof of real Riesz-Thorin with constant 1 via the 2x2 Hadamard operator.

open scoped ENNReal

private def hadamard : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x i := if i = 0 then x 0 + x 1 else x 0 - x 1
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

private lemma lpNorm_eq_sum_fin2 {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) (x : Fin 2 → ℝ) :
    OMA.S_mo_365696.lpNorm p x =
      (|x 0| ^ p.toReal + |x 1| ^ p.toReal) ^ (1 / p.toReal) := by
  unfold OMA.S_mo_365696.lpNorm
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [PiLp.norm_eq_sum hp_pos]
  simp [Fin.sum_univ_two, Real.norm_eq_abs]

private lemma hadamard_bound_top_one (x : Fin 2 → ℝ) :
    OMA.S_mo_365696.lpNorm (ENNReal.ofReal 1) (hadamard x) ≤
      2 * OMA.S_mo_365696.lpNorm ⊤ x := by
  have h1 : ENNReal.ofReal 1 = 1 := ENNReal.ofReal_one
  rw [h1, lpNorm_eq_sum_fin2 one_ne_zero ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
  have h0 : |x 0| ≤ OMA.S_mo_365696.lpNorm ⊤ x := by
    simpa [OMA.S_mo_365696.lpNorm, Real.norm_eq_abs] using
      PiLp.norm_apply_le (WithLp.toLp (⊤ : ℝ≥0∞) x) (0 : Fin 2)
  have h2 : |x 1| ≤ OMA.S_mo_365696.lpNorm ⊤ x := by
    simpa [OMA.S_mo_365696.lpNorm, Real.norm_eq_abs] using
      PiLp.norm_apply_le (WithLp.toLp (⊤ : ℝ≥0∞) x) (1 : Fin 2)
  have hx0 := abs_le.mp h0
  have hx1 := abs_le.mp h2
  change |x 0 + x 1| + |x 0 - x 1| ≤ 2 * OMA.S_mo_365696.lpNorm ⊤ x
  rcases abs_cases (x 0 + x 1) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
    rcases abs_cases (x 0 - x 1) with ⟨hb, _⟩ | ⟨hb, _⟩ <;> linarith

private lemma hadamard_bound_two_two (x : Fin 2 → ℝ) :
    OMA.S_mo_365696.lpNorm (ENNReal.ofReal 2) (hadamard x) ≤
      Real.sqrt 2 * OMA.S_mo_365696.lpNorm (ENNReal.ofReal 2) x := by
  have hne0 : ENNReal.ofReal 2 ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]
    norm_num
  have hnetop : ENNReal.ofReal 2 ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [lpNorm_eq_sum_fin2 hne0 hnetop, lpNorm_eq_sum_fin2 hne0 hnetop]
  rw [ENNReal.toReal_ofReal (by norm_num)]
  have hsq : |hadamard x 0| ^ (2 : ℝ) + |hadamard x 1| ^ (2 : ℝ) =
      2 * (|x 0| ^ (2 : ℝ) + |x 1| ^ (2 : ℝ)) := by
    have h2 : ∀ a : ℝ, |a| ^ (2 : ℝ) = a ^ 2 := fun a => by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [h2, h2, h2, h2]
    change (x 0 + x 1) ^ 2 + (x 0 - x 1) ^ 2 = 2 * (x 0 ^ 2 + x 1 ^ 2)
    ring
  rw [hsq, Real.mul_rpow (by norm_num) (by positivity), Real.sqrt_eq_rpow]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365696.main) := by
  intro hmain
  let p₀ : ℝ≥0∞ := ⊤
  let q₀ : ℝ≥0∞ := ENNReal.ofReal 1
  let p₁ : ℝ≥0∞ := ENNReal.ofReal 2
  let q₁ : ℝ≥0∞ := ENNReal.ofReal 2
  let p : ℝ≥0∞ := ENNReal.ofReal 4
  let q : ℝ≥0∞ := ENNReal.ofReal (4 / 3)
  let θ : ℝ := 1 / 2
  have hp₀ : (1 : ℝ≥0∞) ≤ p₀ := le_top
  have hq₀ : (1 : ℝ≥0∞) ≤ q₀ := by simp [q₀]
  have hp₁ : (1 : ℝ≥0∞) ≤ p₁ := by
    dsimp [p₁]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hq₁ : (1 : ℝ≥0∞) ≤ q₁ := hp₁
  have hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹ := by
    dsimp [p, p₀, p₁, θ]
    rw [ENNReal.inv_top, mul_zero, zero_add,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹ := by
    dsimp [q, q₀, q₁, θ]
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let x : Fin 2 → ℝ := fun i => if i = 0 then 2 else 1
  have hineq := hmain 2 2 hadamard p₀ q₀ p₁ q₁ p q θ
    hp₀ hq₀ hp₁ hq₁ (by norm_num) (by norm_num) hp_eq hq_eq
    2 (Real.sqrt 2) (by norm_num) (Real.sqrt_nonneg 2)
    hadamard_bound_top_one hadamard_bound_two_two x
  have hp_ne0 : p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)
  have hq_ne0 : q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)
  rw [lpNorm_eq_sum_fin2 hq_ne0 ENNReal.ofReal_ne_top,
      lpNorm_eq_sum_fin2 hp_ne0 ENNReal.ofReal_ne_top] at hineq
  have hq_tr : q.toReal = 4 / 3 := ENNReal.toReal_ofReal (by norm_num)
  have hp_tr : p.toReal = 4 := ENNReal.toReal_ofReal (by norm_num)
  rw [hq_tr, hp_tr] at hineq
  have hTx0 : |hadamard x 0| = 3 := by
    change |(2 : ℝ) + 1| = 3
    norm_num
  have hTx1 : |hadamard x 1| = 1 := by
    change |(2 : ℝ) - 1| = 1
    norm_num
  have hx0 : |x 0| = 2 := by simp [x]
  have hx1 : |x 1| = 1 := by simp [x]
  rw [hTx0, hTx1, hx0, hx1, Real.one_rpow, Real.one_rpow] at hineq
  have h24 : (2 : ℝ) ^ (4 : ℝ) = 16 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h24] at hineq
  have hpow4 : (((3 : ℝ) ^ (4 / 3 : ℝ) + 1) ^ (1 / (4 / 3 : ℝ))) ^ (4 : ℕ) ≤
      ((2 : ℝ) ^ (1 - θ) * (Real.sqrt 2) ^ θ * ((16 : ℝ) + 1) ^ (1 / (4 : ℝ))) ^ (4 : ℕ) :=
    pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hineq 4
  have hlhs : (((3 : ℝ) ^ (4 / 3 : ℝ) + 1) ^ (1 / (4 / 3 : ℝ))) ^ (4 : ℕ) =
      ((3 : ℝ) ^ (4 / 3 : ℝ) + 1) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [show (1 / (4 / 3 : ℝ)) * (4 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrhs : ((2 : ℝ) ^ (1 - θ) * (Real.sqrt 2) ^ θ * ((16 : ℝ) + 1) ^ (1 / (4 : ℝ))) ^ (4 : ℕ) =
      136 := by
    rw [mul_pow, mul_pow]
    have hA : ((2 : ℝ) ^ (1 - θ)) ^ (4 : ℕ) = 4 := by
      dsimp [θ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [show (1 - 1 / 2 : ℝ) * (4 : ℕ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hB : ((Real.sqrt 2) ^ θ) ^ (4 : ℕ) = 2 := by
      dsimp [θ]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [show ((1 / 2 : ℝ) * (1 / 2)) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hC : (((16 : ℝ) + 1) ^ (1 / (4 : ℝ))) ^ (4 : ℕ) = 17 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [show (1 / (4 : ℝ)) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
      norm_num
    rw [hA, hB, hC]
    norm_num
  rw [hlhs, hrhs] at hpow4
  have h3gt : (21 / 5 : ℝ) < (3 : ℝ) ^ (4 / 3 : ℝ) := by
    by_contra hle
    push Not at hle
    have h3 : ((3 : ℝ) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) ≤ (21 / 5 : ℝ) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle 3
    have h81 : ((3 : ℝ) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) = 81 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [show (4 / 3 : ℝ) * (3 : ℕ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [h81] at h3
    norm_num at h3
  have hcube : (26 / 5 : ℝ) ^ (3 : ℕ) < ((3 : ℝ) ^ (4 / 3 : ℝ) + 1) ^ (3 : ℕ) := by
    have hlt : (26 / 5 : ℝ) < (3 : ℝ) ^ (4 / 3 : ℝ) + 1 := by linarith
    exact pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
  linarith [show (136 : ℝ) < (26 / 5 : ℝ) ^ (3 : ℕ) by norm_num]
