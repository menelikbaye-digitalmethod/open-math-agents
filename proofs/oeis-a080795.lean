import OMAStatements.S_oeis_a080795

open PowerSeries OMA.S_oeis_a080795

theorem OMA.solution : type_of% @OMA.S_oeis_a080795.main := by
  have hR : sqrtTwo ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hC : ∀ t x : ℝ, rescale t (C x) = C x := fun t x => by
    ext k; cases k <;> simp [coeff_rescale, coeff_C]
  have hcc : ∀ t : ℝ, constantCoeff (rescale t (exp ℝ)) = 1 := fun t => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]; simp
  set r : PowerSeries ℝ := C sqrtTwo
  set h : PowerSeries ℝ := C (1 / 2 : ℝ)
  set c : PowerSeries ℝ := C (3 - 2 * sqrtTwo)
  set e : PowerSeries ℝ := rescale sqrtTwo exponential
  set f : PowerSeries ℝ := rescale (-sqrtTwo) exponential
  set d₁ : PowerSeries ℝ := 1 - c * e ^ 2
  set d₂ : PowerSeries ℝ := 1 - c * f ^ 2
  set u₁ : PowerSeries ℝ := 1 - h * (e - f)
  set u₂ : PowerSeries ℝ := 1 + h * (e - f)
  set B : PowerSeries ℝ := rescale sqrtTwo oddPartitionEGF
  have hrc : r ^ 2 = 2 := by rw [← map_pow, hR]; exact map_ofNat C 2
  have h2h : 2 * h = 1 := by rw [← map_ofNat C 2, ← map_mul]; norm_num
  have hce : c = 3 - 2 * r := by simp only [c, r, map_sub, map_mul, map_ofNat]
  have hhr : C (sqrtTwo / 2) = h * r := by rw [← map_mul]; congr 1; ring
  have hef : e * f = 1 := by simpa [e, f, exponential] using exp_mul_exp_eq_exp_add sqrtTwo (-sqrtTwo)
  have he2 : rescale (2 * sqrtTwo) exponential = e ^ 2 := by
    simpa [e, exponential, pow_two, two_mul] using (exp_mul_exp_eq_exp_add sqrtTwo sqrtTwo (A := ℝ)).symm
  have hd10 : constantCoeff d₁ ≠ 0 := by
    simp only [d₁, c, e, exponential, map_sub, map_mul, map_pow, map_one, constantCoeff_C, hcc]; nlinarith
  have hA1 : minimaxEGF * d₁ = h * r * (1 + c * e ^ 2) := by
    rw [show minimaxEGF = h * r * (1 + c * e ^ 2) * d₁⁻¹ by simp only [minimaxEGF, hhr, he2, c, d₁],
      mul_assoc, PowerSeries.inv_mul_cancel _ hd10, mul_one]
  have hA2 : rescale (-1 : ℝ) minimaxEGF * d₂ = h * r * (1 + c * f ^ 2) := by
    simpa [d₁, d₂, c, h, r, e, f, rescale_rescale, hC] using congrArg (rescale (-1 : ℝ)) hA1
  have hB0 : oddPartitionEGF * (1 - h * (exponential - rescale (-1 : ℝ) exponential)) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp [exponential, hcc])
  have hB1 : B * u₁ = 1 := by
    simpa [B, u₁, h, e, f, hC, rescale_rescale] using congrArg (rescale sqrtTwo) hB0
  have hB2 : rescale (-1 : ℝ) B * u₂ = 1 := by
    have h' := congrArg (rescale (-1 : ℝ)) hB1
    simp only [map_mul, map_sub, map_one, u₁, h, e, f, hC, rescale_rescale, mul_neg_one, neg_neg] at h'
    dsimp only [u₂, h, e, f]; linear_combination h'
  have hD : d₁ * d₂ * u₁ * u₂ ≠ 0 := fun h0 => by
    have := congrArg constantCoeff h0
    simp only [d₁, d₂, u₁, u₂, c, h, e, f, exponential, map_mul, map_sub, map_add, map_pow, map_one,
      map_zero, constantCoeff_C, hcc] at this
    nlinarith
  have heven : minimaxEGF + rescale (-1 : ℝ) minimaxEGF = B + rescale (-1 : ℝ) B := by
    apply mul_right_cancel₀ hD
    have hp : (1 + c * e ^ 2) * d₂ + (1 + c * f ^ 2) * d₁ = 2 * (1 - c ^ 2) := by
      dsimp only [d₁, d₂]; linear_combination -2 * c ^ 2 * (e * f + 1) * hef
    have hu : u₁ * u₂ = h ^ 2 * (6 - e ^ 2 - f ^ 2) := by
      dsimp only [u₁, u₂]; linear_combination -(2 * h + 1) * h2h + 2 * h ^ 2 * hef
    have hd : d₁ * d₂ = c * (6 - e ^ 2 - f ^ 2) := by
      dsimp only [d₁, d₂]
      linear_combination (c - 3 - 2 * r) * hce + 4 * hrc + c ^ 2 * (e * f + 1) * hef
    have hk : 2 * h ^ 3 * r * (1 - c ^ 2) = 2 * c := by
      linear_combination (-2 * h ^ 3 * r * (c + 3 - 2 * r) - 16 * h ^ 3) * hce +
        2 * h ^ 3 * (12 - 4 * r) * hrc + 2 * c * (4 * h ^ 2 + 2 * h + 1) * h2h
    have hu12 : u₁ + u₂ = 2 := by dsimp only [u₁, u₂]; ring
    calc (minimaxEGF + rescale (-1 : ℝ) minimaxEGF) * (d₁ * d₂ * u₁ * u₂)
        = h * r * ((1 + c * e ^ 2) * d₂ + (1 + c * f ^ 2) * d₁) * (u₁ * u₂) := by
          linear_combination d₂ * u₁ * u₂ * hA1 + d₁ * u₁ * u₂ * hA2
      _ = (2 * h ^ 3 * r * (1 - c ^ 2)) * (6 - e ^ 2 - f ^ 2) := by rw [hp, hu]; ring
      _ = 2 * (d₁ * d₂) := by rw [hk, hd]; ring
      _ = (B + rescale (-1 : ℝ) B) * (d₁ * d₂ * u₁ * u₂) := by
          linear_combination -d₁ * d₂ * u₂ * hB1 - d₁ * d₂ * u₁ * hB2 - d₁ * d₂ * hu12
  intro n _
  have hc := congrArg (coeff (2 * n)) heven
  simp only [map_add, B, coeff_rescale, pow_mul, hR] at hc
  norm_num at hc
  have hcoeff : coeff (2 * n) minimaxEGF = 2 ^ n * coeff (2 * n) oddPartitionEGF := by linarith
  simp only [minimaxCount, oddPartitionCount, hcoeff]; ring
