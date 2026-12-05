import OMAStatements.S_mo_359177

namespace OMA.P_mo_359177

open OMA.S_mo_359177 NNReal ENNReal

theorem sum_dist {A : Type} [MetricSpace A] (x y : WithLp 1 (ℝ × A)) :
    dist x y = |x.fst - y.fst| + dist x.snd y.snd := by
  rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp [Real.dist_eq]

/-- A real-line factor allows extension at every radius in the sum metric. -/
theorem extend_prod (A : Type) [MetricSpace A] : Extends (WithLp 1 (ℝ × A)) := by
  intro x y r _ h
  let t := r - dist x y
  have ht : 0 < t := sub_pos.mpr h
  by_cases hxy : x.fst ≤ y.fst
  · let z : WithLp 1 (ℝ × A) := WithLp.toLp 1 (y.fst + t, y.snd)
    have hyz : dist y z = t := by
      rw [sum_dist]
      change |y.fst - (y.fst + t)| + dist y.snd y.snd = t
      rw [dist_self, add_zero, abs_of_nonpos (by linarith)]
      ring
    have hxz : dist x z = r := by
      rw [sum_dist]
      change |x.fst - (y.fst + t)| + dist x.snd y.snd = r
      rw [abs_of_nonpos (by linarith)]
      have he := sum_dist x y
      rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at he
      dsimp [t]
      linarith
    exact ⟨z, by rw [hyz, hxz]; exact add_sub_cancel _ _, hxz⟩
  · have hyx : y.fst ≤ x.fst := le_of_lt (lt_of_not_ge hxy)
    let z : WithLp 1 (ℝ × A) := WithLp.toLp 1 (y.fst - t, y.snd)
    have hyz : dist y z = t := by
      rw [sum_dist]
      change |y.fst - (y.fst - t)| + dist y.snd y.snd = t
      rw [dist_self, add_zero, abs_of_nonneg (by linarith)]
      ring
    have hxz : dist x z = r := by
      rw [sum_dist]
      change |x.fst - (y.fst - t)| + dist x.snd y.snd = r
      rw [abs_of_nonneg (by linarith)]
      have he := sum_dist x y
      rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at he
      dsimp [t]
      linarith
    exact ⟨z, by rw [hyz, hxz]; exact add_sub_cancel _ _, hxz⟩

theorem prod_not_convex : ¬ MengerConvex (WithLp 1 (ℝ × ℤ)) := by
  intro h
  let x : WithLp 1 (ℝ × ℤ) := WithLp.toLp 1 (0, 0)
  let y : WithLp 1 (ℝ × ℤ) := WithLp.toLp 1 (0, 1)
  have hxy : x ≠ y := by
    intro he
    have hc := congrArg (fun p : WithLp 1 (ℝ × ℤ) => p.snd) he
    norm_num [x, y] at hc
  obtain ⟨z, hzx, hzy, hz⟩ := h x y hxy
  simp [sum_dist, Int.dist_eq, x, y, abs_neg] at hz
  by_cases hs : z.snd ≤ 0
  · have hr : (z.snd : ℝ) ≤ 0 := by exact_mod_cast hs
    rw [abs_of_nonpos hr, abs_of_nonpos (by linarith : (z.snd : ℝ) - 1 ≤ 0)] at hz
    have ha : |z.fst| = 0 := by linarith [abs_nonneg z.fst]
    have hb : (z.snd : ℝ) = 0 := by linarith [abs_nonneg z.fst]
    exact hzx (WithLp.ofLp_injective 1 (Prod.ext (abs_eq_zero.mp ha) (by exact_mod_cast hb)))
  · have hs' : 1 ≤ z.snd := by omega
    have hr : (1 : ℝ) ≤ z.snd := by exact_mod_cast hs'
    rw [abs_of_nonneg (by linarith : 0 ≤ (z.snd : ℝ)),
      abs_of_nonneg (sub_nonneg.mpr hr)] at hz
    have ha : |z.fst| = 0 := by linarith [abs_nonneg z.fst]
    have hb : (z.snd : ℝ) = 1 := by linarith [abs_nonneg z.fst]
    exact hzy (WithLp.ofLp_injective 1 (Prod.ext (abs_eq_zero.mp ha) (by exact_mod_cast hb)))

theorem nnreal_convex : MengerConvex ℝ≥0 := by
  intro x y hxy
  let z : ℝ≥0 := (x + y) / 2
  have hz : (z : ℝ) = ((x : ℝ) + (y : ℝ)) / 2 := by simp [z]
  have hc : (x : ℝ) ≠ (y : ℝ) := fun h => hxy (Subtype.ext h)
  refine ⟨z, ?_, ?_, ?_⟩
  · intro h
    have he := congrArg (fun a : ℝ≥0 => (a : ℝ)) h
    exact hc (by linarith)
  · intro h
    have he := congrArg (fun a : ℝ≥0 => (a : ℝ)) h
    exact hc (by linarith)
  · change |(x : ℝ) - (z : ℝ)| + |(z : ℝ) - (y : ℝ)| = |(x : ℝ) - (y : ℝ)|
    rcases le_total (x : ℝ) (y : ℝ) with h | h
    · rw [abs_of_nonpos (by linarith : (x : ℝ) - z ≤ 0),
        abs_of_nonpos (by linarith : (z : ℝ) - y ≤ 0), abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ (x : ℝ) - z),
        abs_of_nonneg (by linarith : 0 ≤ (z : ℝ) - y), abs_of_nonneg (sub_nonneg.mpr h)]
      ring

theorem nnreal_not_extends : ¬ Extends ℝ≥0 := by
  intro h
  have h10 : dist (1 : ℝ≥0) 0 = 1 := by change |(1 : ℝ) - 0| = 1; norm_num
  obtain ⟨z, hz1, hz2⟩ := h 1 0 2 (by norm_num) (by rw [h10]; norm_num)
  rw [h10, hz2] at hz1
  change 1 + |(0 : ℝ) - (z : ℝ)| = 2 at hz1
  change |(1 : ℝ) - (z : ℝ)| = 2 at hz2
  have hz_nonneg : 0 ≤ (z : ℝ) := NNReal.coe_nonneg z
  rw [zero_sub, abs_neg, abs_of_nonneg hz_nonneg] at hz1
  have hz : (z : ℝ) = 1 := by linarith
  rw [hz, sub_self, abs_zero] at hz2
  norm_num at hz2

end OMA.P_mo_359177

open OMA.P_mo_359177

theorem OMA.solution : type_of% @OMA.S_mo_359177.main := by
  exact ⟨⟨WithLp 1 (ℝ × ℤ), inferInstance, inferInstance, extend_prod ℤ, prod_not_convex⟩,
    ⟨NNReal, inferInstance, inferInstance, nnreal_convex, nnreal_not_extends⟩⟩
