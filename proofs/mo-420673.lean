import OMAStatements.S_mo_420673

open Filter Set MeasureTheory
open scoped Topology

namespace BrownianRecordAge

noncomputable section

theorem lifetime_tail (a : ℝ) (ha : 0 < a) : lifetimeTail a = 2 / Real.sqrt a := by
  unfold lifetimeTail
  rw [integral_Ioi_rpow_of_lt (by norm_num : -(3:ℝ)/2 < -1) ha]
  norm_num
  rw [Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow]
  ring

theorem condition_on_age (a s : ℝ) (ha : 0 < a) (hs : 0 ≤ s) :
    lifetimeTail (a+s) / lifetimeTail a = survival a s := by
  rw [lifetime_tail _ (by positivity), lifetime_tail _ ha, survival]
  field_simp [(Real.sqrt_pos.2 ha).ne', (Real.sqrt_pos.2 (by positivity : 0<a+s)).ne']

theorem survival_zero (a : ℝ) (ha : 0 < a) : survival a 0 = 1 := by
  simp [survival, (Real.sqrt_pos.2 ha).ne']

theorem survival_cocycle (a s t : ℝ) (ha : 0 < a) (hs : 0 ≤ s) :
    survival a (s+t) = survival a s * survival (a+s) t := by
  unfold survival
  rw [← add_assoc]
  field_simp [(Real.sqrt_pos.2 (by positivity : 0<a+s)).ne']

theorem survival_derivative (a s : ℝ) (has : 0 < a+s) :
    HasDerivAt (survival a) (-survival a s / (2*(a+s))) s := by
  have lin : HasDerivAt (fun t : ℝ => a+t) 1 s := (hasDerivAt_id s).const_add a
  have sq := lin.sqrt has.ne'
  have hd := (Real.sqrt_pos.2 has).ne'
  have derivative :
      (0*Real.sqrt (a+s)-Real.sqrt a*(1/(2*Real.sqrt (a+s))))/(Real.sqrt (a+s))^2 =
        -survival a s / (2*(a+s)) := by
    rw [survival]
    field_simp [hd, has.ne']
    rw [Real.sq_sqrt has.le]
    ring
  rw [← derivative]
  exact (hasDerivAt_const s (Real.sqrt a)).div sq hd

theorem survival_increases_with_age (a b s : ℝ) (ha : 0 < a) (hab : a < b) (hs : 0 < s) :
    survival a s < survival b s := by
  have hb := ha.trans hab
  simp only [survival, ← Real.sqrt_div ha.le, ← Real.sqrt_div hb.le]
  apply Real.sqrt_lt_sqrt (div_nonneg ha.le (by positivity))
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  calc
    a*(b+s) = a*b+a*s := by ring
    _ < a*b+b*s := by linarith [mul_lt_mul_of_pos_right hab hs]
    _ = b*(a+s) := by ring

theorem survival_not_memoryless (a s t : ℝ) (ha : 0 < a) (hs : 0 < s) (ht : 0 < t) :
    survival a s * survival a t < survival a (s+t) := by
  rw [survival_cocycle a s t ha hs.le]
  apply mul_lt_mul_of_pos_left (survival_increases_with_age a (a+s) t ha (by linarith) ht)
  exact div_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 (by positivity))

theorem generator_interior (a : ℝ) (ha : 0 < a) (stay continuation : ℝ → ℝ)
    (d atReset : ℝ) (hStay : HasDerivAt stay d a)
    (hRestart : Tendsto continuation (𝓝[>] (0:ℝ)) (𝓝 atReset)) :
    Tendsto (fun s => (oneStep a stay continuation s - stay a) / s) (𝓝[>] (0:ℝ))
      (𝓝 (d + (atReset-stay a)/(2*a))) := by
  have s0 := survival_zero a ha
  have hS := survival_derivative a 0 (by simpa using ha)
  have hslope := hS.tendsto_slope_zero_right
  simp only [zero_add, add_zero, s0, smul_eq_mul, neg_div, one_div] at hslope
  have hslope' : Tendsto (fun s => (survival a s-1)/s) (𝓝[>] (0:ℝ)) (𝓝 (-(2*a)⁻¹)) := by
    simpa only [div_eq_mul_inv, mul_comm] using hslope
  have hStaySlope : Tendsto (fun s => (stay (a+s)-stay a)/s) (𝓝[>] (0:ℝ)) (𝓝 d) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hStay.tendsto_slope_zero_right
  have hSvalue : Tendsto (survival a) (𝓝[>] (0:ℝ)) (𝓝 (1:ℝ)) := by
    rw [← s0]
    exact hS.continuousAt.continuousWithinAt
  have hRestartValue : Tendsto (fun s => continuation s-stay a) (𝓝[>] (0:ℝ)) (𝓝 (atReset-stay a)) :=
    hRestart.sub tendsto_const_nhds
  have product := (hSvalue.mul hStaySlope).add (hslope'.neg.mul hRestartValue)
  have target : (1:ℝ)*d + -(-(2*a)⁻¹)*(atReset-stay a) =
      d+(atReset-stay a)/(2*a) := by ring
  rw [target] at product
  refine product.congr' (Eventually.of_forall fun s => ?_)
  dsimp only [oneStep]
  simp only [div_eq_mul_inv]
  ring


end

end BrownianRecordAge

open BrownianRecordAge in
theorem OMA.solution : type_of% @OMA.S_mo_420673.main :=
  ⟨condition_on_age, survival_cocycle, survival_derivative, survival_increases_with_age,
    survival_not_memoryless, generator_interior⟩
