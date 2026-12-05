import OMAStatements.S_mo_230623
import Mathlib

open OMA.S_mo_230623 Complex Filter Topology

noncomputable def coefficient (z : ℂ) : ℝ := (1 + normSq z)⁻¹

private theorem coefficient_smooth : ContDiff ℝ ⊤ coefficient := by
  unfold coefficient
  apply ContDiff.inv
  · change ContDiff ℝ ⊤ (fun z : ℂ => 1 + (reCLM z * reCLM z + imCLM z * imCLM z))
    fun_prop
  · intro x; have := normSq_nonneg x; linarith

private theorem no_map (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (h0 : (0:ℂ) ∈ U) (hf : DifferentiableOn ℂ f U)
    (h : ∀ z ∈ U, normSq (deriv f z) = coefficient z) : False := by
  have hfac (z : ℂ) : coefficient z ≤ 1 := by
    unfold coefficient
    have hh : 1 ≤ 1 + normSq z := by linarith [normSq_nonneg z]
    exact inv_le_one_of_one_le₀ hh
  have hnorm (z : ℂ) (hz : z ∈ U) : ‖deriv f z‖ ≤ 1 := by
    have hh := h z hz
    rw [normSq_eq_norm_sq] at hh
    have := hfac z
    nlinarith [norm_nonneg (deriv f z)]
  have hnorm0 : ‖deriv f 0‖ = 1 := by
    have hh := h 0 h0
    rw [normSq_eq_norm_sq] at hh
    have hc : coefficient 0 = 1 := by simp [coefficient]
    rw [hc] at hh
    nlinarith [norm_nonneg (deriv f 0)]
  have hm : IsLocalMax (norm ∘ deriv f) 0 := by
    filter_upwards [hU.mem_nhds h0] with z hz
    simpa [Function.comp_def, hnorm0] using hnorm z hz
  have hd : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ (deriv f) z := by
    filter_upwards [hU.mem_nhds h0] with z hz
    exact (hf.deriv hU z hz).differentiableAt (hU.mem_nhds hz)
  have he := Complex.eventually_eq_of_isLocalMax_norm hd hm
  have he' : ∀ᶠ z in 𝓝 (0:ℂ), coefficient z = 1 := by
    filter_upwards [he, hU.mem_nhds h0] with z hz hzu
    rw [← h z hzu, hz, normSq_eq_norm_sq, hnorm0]
    norm_num
  obtain ⟨ε,hε,heps⟩ := Metric.eventually_nhds_iff.mp he'
  have ht := heps (y := ((ε/2:ℝ):ℂ)) (by
    simpa [Complex.dist_eq, Complex.norm_real, abs_of_pos hε] using half_lt_self hε)
  simp [coefficient, Complex.normSq_apply] at ht
  exact (ne_of_gt hε) ht

theorem OMA.solution : type_of% @OMA.S_mo_230623.main := by
  let K : ConformalKahlerPlane := ⟨coefficient, coefficient_smooth, fun z => by
    unfold coefficient
    apply inv_pos.mpr
    have := normSq_nonneg z
    linarith⟩
  refine ⟨K, ?_⟩
  rintro ⟨U,f,hU,h0,hf,hpres⟩
  apply no_map f U hU h0 hf
  intro z hz
  have hh := hpres z hz 1 I
  simpa [omega, K, Complex.mul_im, Complex.mul_re, Complex.normSq_apply] using hh.symm
