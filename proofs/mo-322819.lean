import OMAStatements.S_mo_322819

/-!
Proof for mo-322819.

Write `z = e(α)` and `a_j = w((j+1)/X)`. Every `|a_j| ≤ M` (the `k = 0` decay bound), so the
sum is at most `M X`. For the other bound, Abel summation against the partial sums
`G_k = z + … + z^k`, which satisfy `|G_k| ≤ 2 / |z - 1|`, gives
`|∑| ≤ (M + L) · 2 / |z - 1|`, where `L` bounds `|w'|` on `[0, 1]` (all points `(j+1)/X`
lie in `(0, 1]`, consecutive ones at distance `1/X`, and there are at most `X` of them).
Finally `|z - 1| = 2 |sin(π β)| ≥ 4 |β|` with `β = α - ⌊α + 1/2⌋ ∈ (-1/2, 1/2]`.
-/

open OMA.S_mo_322819 Finset

namespace OMA.P_mo_322819

theorem geom_bound (z : ℂ) (hz : ‖z‖ = 1) (h1 : z ≠ 1) (k : ℕ) :
    ‖∑ i ∈ range k, z ^ (i + 1)‖ ≤ 2 / ‖z - 1‖ := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.2 h1
  have e : ∑ i ∈ range k, z ^ (i + 1) = z * ((z ^ k - 1) / (z - 1)) := by
    rw [← geom_sum_eq h1 k, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [e, norm_mul, hz, one_mul, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc ‖z ^ k - 1‖ ≤ ‖z ^ k‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num

theorem phase_norm (α : ℝ) : ‖phase α‖ = 1 := by
  unfold phase
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

theorem phase_lower (α : ℝ) : 4 * distanceToInt α ≤ ‖phase α - 1‖ := by
  set m : ℤ := ⌊α + 1 / 2⌋ with hm
  set β : ℝ := α - m with hβ
  have hb1 : (m : ℝ) ≤ α + 1 / 2 := Int.floor_le _
  have hb2 : α + 1 / 2 < m + 1 := Int.lt_floor_add_one _
  have hd : distanceToInt α = |β| := rfl
  have hph : phase α = Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) := by
    unfold phase
    have : Complex.I * ((2 * Real.pi * α : ℝ) : ℂ) =
        Complex.I * ((2 * Real.pi * β : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hβ]; push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hd, hph, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_two]
  have harg : 2 * Real.pi * β / 2 = Real.pi * β := by ring
  rw [harg]
  have hpi := Real.pi_pos
  rcases le_or_gt 0 β with h | h
  · have hs := Real.mul_le_sin (x := Real.pi * β) (by positivity) (by nlinarith)
    rw [abs_of_nonneg h]
    have : 2 / Real.pi * (Real.pi * β) = 2 * β := by field_simp
    rw [this] at hs
    have := le_abs_self (Real.sin (Real.pi * β))
    linarith
  · have hs := Real.mul_le_sin (x := Real.pi * (-β)) (by nlinarith) (by nlinarith)
    rw [abs_of_neg h]
    have : 2 / Real.pi * (Real.pi * (-β)) = 2 * (-β) := by field_simp
    rw [this] at hs
    simp only [mul_neg, Real.sin_neg] at hs
    have := neg_abs_le (Real.sin (Real.pi * β))
    linarith

theorem lip (w : ℝ → ℂ) (hw : ContDiff ℝ ⊤ w) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ‖w y - w x‖ ≤ L * ‖y - x‖ := by
  have hc : Continuous (deriv w) := hw.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx y hy => ?_⟩
  exact Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => (hw.differentiable (by simp)).differentiableAt)
    (fun z hz => (hC z hz).trans (le_max_left _ _)) (convex_Icc 0 1) hx hy

end OMA.P_mo_322819

open OMA.P_mo_322819 in
theorem OMA.solution : type_of% @OMA.S_mo_322819.main := by
  intro w hw hdec
  obtain ⟨M, hM⟩ := hdec 0
  simp only [pow_zero, one_mul] at hM
  obtain ⟨L, hL0, hL⟩ := lip w hw
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M + L + 1, by linarith, ?_⟩
  intro α X hX
  set N := ⌊X⌋₊ with hNdef
  have hN : (N : ℝ) ≤ X := Nat.floor_le hX.le
  set z := phase α with hzdef
  have hz : ‖z‖ = 1 := phase_norm α
  set T := ∑ j ∈ range N, w (((j : ℝ) + 1) / X) * z ^ (j + 1) with hT
  -- first bound
  have b1 : ‖T‖ ≤ M * X := by
    calc ‖T‖ ≤ ∑ j ∈ range N, ‖w (((j : ℝ) + 1) / X) * z ^ (j + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ range N, M := by
        apply sum_le_sum
        intro j _
        rw [norm_mul, norm_pow, hz, one_pow, mul_one]
        exact hM _
      _ = N * M := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ X * M := by nlinarith
      _ = M * X := mul_comm _ _
  have hC0 : 0 ≤ M + L + 1 := by linarith
  by_cases hd : distanceToInt α = 0
  · rw [if_pos hd]
    nlinarith
  rw [if_neg hd]
  have hdpos : 0 < distanceToInt α := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd)
  set d := distanceToInt α
  have hlow : 4 * d ≤ ‖z - 1‖ := phase_lower α
  have hz1 : z ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hlow
    linarith
  have hzpos : 0 < ‖z - 1‖ := by linarith
  set B := 2 / ‖z - 1‖ with hB
  have hB0 : 0 ≤ B := by positivity
  have hBd : B ≤ 1 / (2 * d) := by
    rw [hB, div_le_div_iff₀ hzpos (by positivity)]
    linarith
  have hG : ∀ k, ‖∑ i ∈ range k, z ^ (i + 1)‖ ≤ B := geom_bound z hz hz1
  -- second bound, by parts
  have hparts := sum_range_by_parts (fun j : ℕ => w (((j : ℝ) + 1) / X))
    (fun j : ℕ => z ^ (j + 1)) N
  simp only [smul_eq_mul] at hparts
  have b2 : ‖T‖ ≤ (M + L) * B := by
    rw [hT, hparts]
    refine (norm_sub_le _ _).trans ?_
    have t1 : ‖w (((↑(N - 1) : ℝ) + 1) / X) * ∑ i ∈ range N, z ^ (i + 1)‖ ≤ M * B := by
      rw [norm_mul]
      exact mul_le_mul (hM _) (hG N) (norm_nonneg _) hM0
    have t2 : ‖∑ i ∈ range (N - 1), (w ((((i + 1 : ℕ) : ℝ) + 1) / X) - w (((i : ℝ) + 1) / X)) *
        ∑ j ∈ range (i + 1), z ^ (j + 1)‖ ≤ L * B := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i ∈ range (N - 1), ‖(w ((((i + 1 : ℕ) : ℝ) + 1) / X) - w (((i : ℝ) + 1) / X)) *
              ∑ j ∈ range (i + 1), z ^ (j + 1)‖
          ≤ ∑ i ∈ range (N - 1), (L / X) * B := by
            apply sum_le_sum
            intro i hi
            rw [mem_range] at hi
            rw [norm_mul]
            apply mul_le_mul _ (hG _) (norm_nonneg _) (by positivity)
            have hi2 : ((i : ℝ) + 2) ≤ X := by
              have : ((i + 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : i + 2 ≤ N)
              push_cast at this
              linarith
            have hx : ((i : ℝ) + 1) / X ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨by positivity, by rw [div_le_one hX]; linarith⟩
            have hy : (((i + 1 : ℕ) : ℝ) + 1) / X ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨by positivity, by rw [div_le_one hX]; push_cast; linarith⟩
            refine (hL _ hx _ hy).trans (le_of_eq ?_)
            rw [Real.norm_eq_abs]
            have : (((i + 1 : ℕ) : ℝ) + 1) / X - ((i : ℝ) + 1) / X = 1 / X := by
              push_cast; field_simp; ring
            rw [this, abs_of_pos (by positivity)]
            ring
        _ = (N - 1 : ℕ) * (L / X * B) := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ L * B := by
            have hN1 : ((N - 1 : ℕ) : ℝ) ≤ X := by
              have : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
              linarith
            have : ((N - 1 : ℕ) : ℝ) * (L / X * B) = (((N - 1 : ℕ) : ℝ) / X) * (L * B) := by
              field_simp
            rw [this]
            have : ((N - 1 : ℕ) : ℝ) / X ≤ 1 := by rw [div_le_one hX]; exact hN1
            have hLB : 0 ≤ L * B := mul_nonneg hL0 hB0
            nlinarith
    linarith
  rw [mul_min_of_nonneg _ _ hC0]
  refine le_min (by nlinarith) ?_
  have : (M + L) * B ≤ (M + L + 1) * d⁻¹ := by
    have h1 : (M + L) * B ≤ (M + L) * (1 / (2 * d)) :=
      mul_le_mul_of_nonneg_left hBd (by linarith)
    have h2 : (M + L) * (1 / (2 * d)) ≤ (M + L + 1) * d⁻¹ := by
      rw [show (1 : ℝ) / (2 * d) = d⁻¹ / 2 by field_simp]
      have : 0 < d⁻¹ := inv_pos.2 hdpos
      nlinarith
    linarith
  linarith
