import OMAStatements.S_mo_141739
import Mathlib
open Complex MeasureTheory

private theorem nz_sphere {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) : z ≠ 0 := by
  intro h
  subst z
  simpa using hz

private theorem monomial (j : ℤ) : circleIntegral (fun z : ℂ => z^j) 0 1 =
    if j = -1 then 2 * (Real.pi : ℂ) * I else 0 := by
  by_cases hj : j = -1
  · subst j
    simpa using (circleIntegral.integral_sub_inv_of_mem_ball (c := 0) (w := 0) (R := 1) (by simp))
  · rw [if_neg hj]
    apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := fun z : ℂ => z^(j+1) / (j+1 : ℤ)) (by norm_num)
    intro z hz
    have hne : ((j+1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (show j+1 ≠ 0 by omega)
    have hd := (hasDerivAt_zpow (j+1) z (Or.inl (nz_sphere hz))).div_const ((j+1 : ℤ) : ℂ)
    simp only [add_sub_cancel_right] at hd
    convert hd.hasDerivWithinAt using 1
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_141739.main := by
  intro m
  refine ⟨((differentiable_const 2).mul Complex.differentiable_cos).pow _, ?_⟩
  dsimp only
  refine ⟨⟨fun z => (1 + z^2)^m, ((differentiable_const 1).add (differentiable_id.pow _)).pow _, by simp, ?_⟩, ?_, ?_⟩
  · intro z hz
    field_simp
  · rw [eq_div_iff Complex.I_ne_zero]
    unfold circleIntegral
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [deriv_circleMap, circleMap_zero]
    simp only [ofReal_one, one_mul, smul_eq_mul]
    let z := Complex.exp ((t : ℂ) * I)
    have hz : z ≠ 0 := Complex.exp_ne_zero _
    change (2 * Complex.cos (t : ℂ))^m * I = (z * I) * ((1 + z^2)^m / z^(m+1))
    have hc : 2 * Complex.cos (t : ℂ) = (1 + z^2) / z := by
      rw [Complex.two_cos, neg_mul, Complex.exp_neg]
      change z + z⁻¹ = _
      field_simp
      ring
    rw [hc, div_pow, pow_succ]
    field_simp
    ring
  · let f : ℕ → ℂ → ℂ := fun k z => (m.choose k : ℂ) * z ^ (2 * (k : ℤ) - m - 1)
    have he : ∀ z : ℂ, z ≠ 0 → (1 + z^2)^m / z^(m+1) = ∑ k ∈ Finset.range (m+1), f k z := by
      intro z hz
      rw [add_comm 1, add_pow, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [one_pow, mul_one, f]
      rw [show (2 * (k : ℤ) - m - 1) = ((2*k : ℕ) : ℤ) - ((m+1 : ℕ) : ℤ) by push_cast; ring,
          zpow_sub₀ hz, zpow_natCast, zpow_natCast, pow_mul]
      ring
    have hcircle : circleIntegral (fun z => (1 + z^2)^m / z^(m+1)) 0 1 =
        ∑ k ∈ Finset.range (m+1), (m.choose k : ℂ) *
          (if 2 * k = m then 2 * (Real.pi : ℂ) * I else 0) := by
      have hs : circleIntegral (fun z => (1 + z^2)^m / z^(m+1)) 0 1 =
          circleIntegral (fun z => ∑ k ∈ Finset.range (m+1), f k z) 0 1 := by
        apply circleIntegral.integral_congr (by norm_num)
        intro z hz
        exact he z (nz_sphere hz)
      rw [hs, circleIntegral.integral_fun_sum]
      · apply Finset.sum_congr rfl
        intro k hk
        dsimp only [f]
        rw [circleIntegral.integral_const_mul, monomial]
        congr 1
        have hh : (2 * (k : ℤ) - m - 1 = -1) ↔ 2*k = m := by omega
        simp only [hh]
      · intro k hk
        apply ContinuousOn.circleIntegrable (by norm_num)
        apply continuousOn_const.mul
        intro z hz
        exact ((hasDerivAt_zpow _ z (Or.inl (nz_sphere hz))).continuousAt).continuousWithinAt
    rw [hcircle]
    by_cases h : 2 * (m / 2) = m
    · rw [if_pos h, Finset.sum_eq_single (m/2)]
      · rw [if_pos h, div_eq_iff Complex.I_ne_zero]
        ring
      · intro k hk hk'
        rw [if_neg (by omega : 2*k ≠ m), mul_zero]
      · intro hh
        exact (hh (Finset.mem_range.mpr (by omega))).elim
    · rw [if_neg h, Finset.sum_eq_zero]
      · simp
      · intro k hk
        rw [if_neg (by omega : 2*k ≠ m), mul_zero]
