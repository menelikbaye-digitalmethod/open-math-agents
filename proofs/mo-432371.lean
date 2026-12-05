import OMAStatements.S_mo_432371
import Mathlib
open OMA.S_mo_432371 Set Filter Topology
noncomputable section
theorem OMA.solution : type_of% @OMA.S_mo_432371.main := by
  refine ⟨id, fun x => 1+x, by fun_prop, by fun_prop, rfl, fun x h => ⟨h, by linarith⟩, ?_, ?_⟩
  · have hd (r : ℝ) : deriv (fun x : ℝ => 1+x) r = 1 := by simpa using ((hasDerivAt_const r (1:ℝ)).add (hasDerivAt_id r)).deriv
    have he : K id (fun x => 1+x) =ᶠ[𝓝[>] (0:ℝ)] fun x => (x^3*(1+x))⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have h : 0 < x := hx
      simp only [K, hd, id_eq, one_div, deriv_inv', neg_neg]
      field_simp <;> ring
    apply Tendsto.congr' he.symm
    apply tendsto_inv_nhdsGT_zero.comp
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have H : Continuous (fun x : ℝ => x^3*(1+x)) := by fun_prop
      simpa [ContinuousWithinAt] using (H.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change 0 < x^3*(1+x)
      have : 0 < x := hx
      positivity
  · let U : Set (ℝ × ℝ × ℝ) := Ioo 1 2 ×ˢ (univ ×ˢ Ioo (-1/10) (1/10))
    refine ⟨U, isOpen_Ioo.prod (isOpen_univ.prod isOpen_Ioo), ⟨(3/2,0,0), by norm_num [U]⟩, ?_⟩
    rintro ⟨r,b,s⟩ hp
    obtain ⟨⟨hr,hr'⟩, -, hs, hs'⟩ := hp
    change 1 < r at hr
    change r < 2 at hr'
    change -1/10 < s at hs
    change s < 1/10 at hs'
    let D := Real.sqrt (r^2+(1+r)^2*s^2)
    have hd : D^2 = r^2+(1+r)^2*s^2 := Real.sq_sqrt (by positivity)
    have hd' : 0 ≤ D := Real.sqrt_nonneg _
    have hdr : r ≤ D := by nlinarith [sq_nonneg ((1+r)*s)]
    have hD : 0 < D := by linarith
    have hr0 : 0 < r := by linarith
    let c := (1+r)^2*s/D
    have hb : (1+r)^2 < 9 := by nlinarith [mul_pos (by linarith : 0 < 2-r) (by linarith : 0 < 4+r)]
    have hc : -1 < c ∧ c < 1 := by
      dsimp [c]; constructor
      · apply (lt_div_iff₀ hD).2; nlinarith [mul_nonneg (sq_nonneg (1+r)) (sub_nonneg.mpr hs.le)]
      · apply (div_lt_iff₀ hD).2; nlinarith [mul_nonneg (sq_nonneg (1+r)) (sub_nonneg.mpr hs'.le)]
    have hq (x : ℝ) (hx : 0 ≤ x) : 0 < (1+x)^2-c^2 := by nlinarith [mul_pos (by linarith [hc.1] : 0<1+c) (by linarith [hc.2] : 0<1-c), sq_nonneg x]
    let v := fun x : ℝ => c*x/((1+x)*Real.sqrt ((1+x)^2-c^2))
    have hv (x : ℝ) (hx : 0 ≤ x) : ContinuousAt v x := by
      have hS := Real.sqrt_pos.2 (hq x hx)
      dsimp [v]; fun_prop (disch := positivity)
    let y := fun x : ℝ => b + ∫ t in r..x, v t
    have hy (x : ℝ) (hx : x ∈ Icc 0 r) : HasDerivAt y (v x) x := by
      have hi : IntervalIntegrable v MeasureTheory.volume r x := ContinuousOn.intervalIntegrable (fun t ht => (hv t (by rw [uIcc_comm, uIcc_of_le hx.2] at ht; linarith [ht.1,hx.1])).continuousWithinAt)
      have hm : Measurable v := by dsimp [v]; fun_prop
      simpa [y] using (intervalIntegral.integral_hasDerivAt_right hi hm.stronglyMeasurable.stronglyMeasurableAtFilter (hv x hx.1)).const_add b
    refine ⟨hr0, y,v,c, fun x hx => (hy x hx).continuousAt.continuousWithinAt, fun x hx => (hv x hx.1).continuousWithinAt, by simp [y], ?_, ?_⟩
    · have H : Real.sqrt ((1+r)^2-c^2) = (1+r)*r/D := by
        apply (Real.sqrt_eq_iff_eq_sq (hq r hr0.le).le (by positivity)).2
        dsimp [c]; field_simp
        rw [hd]
        ring
      change c*r/((1+r)*Real.sqrt ((1+r)^2-c^2)) = s
      rw [H]; dsimp [c]; field_simp <;> ring
    · intro x hx
      refine ⟨hy x ⟨hx.1.le,hx.2⟩, ?_⟩
      have h := hq x hx.1.le
      have hS := Real.sq_sqrt h.le
      have hpS := Real.sqrt_pos.2 h
      have X := hx.1
      change 0 < x at X
      have H : Real.sqrt (x^2+(1+x)^2*v x^2) = x*(1+x)/Real.sqrt ((1+x)^2-c^2) := by
        apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
        dsimp [v]; field_simp
        rw [hS]
        ring
      simp only [id_eq,H]; dsimp [v]; field_simp <;> ring
