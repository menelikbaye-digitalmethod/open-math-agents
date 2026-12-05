import OMAStatements.S_mo_504689

-- Problem: Irrational elements of a C*-algebra (MathOverflow 504689)
-- Statement: statements/mo-504689.lean (OMA.S_mo_504689.main)
-- Proof outline:
-- 1. Disconnectedness for A = C(Circle, ℂ): elements whose spectrum avoids ℚ are nowhere-zero
--    on Circle; the subset V of functions admitting a continuous global logarithm and its
--    complement U \ V form disjoint open sets separating const I from z ↦ √2 * z.
-- 2. Connectedness for M₂(ℂ): upper-triangularize any M via a unit eigenvector, contract the
--    off-diagonal entry to 0, and deform both irrational eigenvalues to I in ℂ \ ℚ.

namespace OMA.P504689

open OMA.S_mo_504689

noncomputable section

section Part1

private abbrev CirAlg := C(Circle, ℂ)

private lemma mem_irrational_cir_iff (f : CirAlg) :
    f ∈ irrationalElements CirAlg ↔ ∀ q : ℚ, ∀ z : Circle, f z ≠ (q : ℂ) := by
  constructor
  · intro hf q z hfz
    apply hf q
    rw [spectrum.mem_iff]
    intro hu
    obtain ⟨g, hg⟩ := hu.exists_right_inv
    have hval := congrArg (fun φ : CirAlg => φ z) hg
    simp only [ContinuousMap.mul_apply, ContinuousMap.sub_apply,
      Algebra.algebraMap_eq_smul_one, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one, ContinuousMap.one_apply, hfz, sub_self, zero_mul] at hval
    exact zero_ne_one hval
  · intro hf q hmem
    rw [spectrum.mem_iff] at hmem
    apply hmem
    let d : CirAlg :=
      ⟨fun z => ((q : ℂ) - f z)⁻¹,
        Continuous.inv₀ (continuous_const.sub f.continuous) fun z => sub_ne_zero.2 (hf q z).symm⟩
    have hmul : (algebraMap ℂ CirAlg (q : ℂ) - f) * d = 1 := by
      ext z
      have hne : (q : ℂ) - f z ≠ 0 := sub_ne_zero.2 (hf q z).symm
      change ((q : ℂ) - f z) * ((q : ℂ) - f z)⁻¹ = 1
      exact mul_inv_cancel₀ hne
    exact IsUnit.of_mul_eq_one d hmul

private lemma mem_slitPlane_of_div_sub_one_lt_one {w : ℂ} (hw : ‖w - 1‖ < 1) :
    w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : 1 - w.re ≤ ‖1 - w‖ := by
    calc 1 - w.re = (1 - w).re := by simp
      _ ≤ |((1 - w).re)| := le_abs_self _
      _ ≤ ‖1 - w‖ := Complex.abs_re_le_norm (1 - w)
  rw [norm_sub_rev] at hre
  linarith

private lemma log_div_continuous {f g : CirAlg}
    (hdiv : ∀ z : Circle, g z / f z ∈ Complex.slitPlane) :
    Continuous (fun z : Circle => Complex.log (g z / f z)) := by
  rw [continuous_iff_continuousAt]
  intro z
  have h1 : ContinuousAt (fun w : Circle => g w / f w) z :=
    ContinuousAt.div g.continuous.continuousAt f.continuous.continuousAt
      (by
        intro hf0
        have h0 := hdiv z
        rw [hf0, div_zero] at h0
        exact Complex.slitPlane_ne_zero h0 rfl)
  exact ContinuousAt.comp (g := Complex.log)
    (Complex.differentiableAt_log (hdiv z)).continuousAt h1

lemma part1_disconnected :
    ¬ IsConnected (irrationalElements CirAlg) := by
  let U : Set CirAlg := {f : CirAlg | ∀ z : Circle, f z ≠ 0}
  let V : Set CirAlg := {f : CirAlg | ∃ h : CirAlg, ∀ z : Circle, Complex.exp (h z) = f z}
  let W : Set CirAlg := U \ V
  have hirr_sub : irrationalElements CirAlg ⊆ U := by
    intro f hf z
    have h0 := (mem_irrational_cir_iff f).1 hf 0 z
    simpa using h0
  have hV_sub : V ⊆ U := by
    rintro f ⟨h, hh⟩ z
    rw [← hh z]
    exact Complex.exp_ne_zero (h z)
  have hmin_pos : ∀ f ∈ U, ∃ ε > 0, ∀ z : Circle, ε ≤ ‖f z‖ := by
    intro f hf
    obtain ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty f.continuous.norm.continuousOn
    refine ⟨‖f z₀‖, norm_pos_iff.2 (hf z₀), fun z => hz₀ (Set.mem_univ z)⟩
  have hV_open : IsOpen V := by
    rw [Metric.isOpen_iff]
    rintro f ⟨h, hh⟩
    have hfU : f ∈ U := hV_sub ⟨h, hh⟩
    obtain ⟨ε, hε, hmin⟩ := hmin_pos f hfU
    refine ⟨ε, hε, fun g hg => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hg
    have hdiv : ∀ z : Circle, g z / f z ∈ Complex.slitPlane := by
      intro z
      apply mem_slitPlane_of_div_sub_one_lt_one
      have hf0 : f z ≠ 0 := hfU z
      have hsub : g z / f z - 1 = (g z - f z) / f z := by
        field_simp
      rw [hsub, norm_div]
      have hle : ‖g z - f z‖ ≤ ‖g - f‖ := ContinuousMap.norm_coe_le_norm (g - f) z
      have hlt : ‖g z - f z‖ < ‖f z‖ := lt_of_le_of_lt hle (lt_of_lt_of_le hg (hmin z))
      exact (div_lt_one (norm_pos_iff.2 hf0)).2 hlt
    let δ : CirAlg := ⟨fun z => Complex.log (g z / f z), log_div_continuous hdiv⟩
    refine ⟨h + δ, fun z => ?_⟩
    simp only [ContinuousMap.add_apply, δ, ContinuousMap.coe_mk, Complex.exp_add, hh z]
    have hne : g z / f z ≠ 0 := Complex.slitPlane_ne_zero (hdiv z)
    rw [Complex.exp_log hne, mul_div_cancel₀ _ (hfU z)]
  have hW_open : IsOpen W := by
    rw [Metric.isOpen_iff]
    intro f ⟨hfU, hfnV⟩
    obtain ⟨ε, hε, hmin⟩ := hmin_pos f hfU
    refine ⟨ε / 2, half_pos hε, fun g hg => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hg
    have hg_min : ∀ z : Circle, ε / 2 < ‖g z‖ := by
      intro z
      have hle : ‖f z - g z‖ ≤ ‖g - f‖ := by
        rw [← norm_neg (f z - g z), neg_sub]
        exact ContinuousMap.norm_coe_le_norm (g - f) z
      linarith [norm_sub_norm_le (f z) (g z), hmin z]
    have hgU : g ∈ U := fun z => norm_pos_iff.1 (lt_trans (half_pos hε) (hg_min z))
    refine ⟨hgU, ?_⟩
    rintro ⟨hg_h, hgh⟩
    have hdiv : ∀ z : Circle, f z / g z ∈ Complex.slitPlane := by
      intro z
      apply mem_slitPlane_of_div_sub_one_lt_one
      have hsub : f z / g z - 1 = (f z - g z) / g z := by
        field_simp [hgU z]
      rw [hsub, norm_div]
      have hle : ‖f z - g z‖ ≤ ‖g - f‖ := by
        rw [← norm_neg (f z - g z), neg_sub]
        exact ContinuousMap.norm_coe_le_norm (g - f) z
      have hlt : ‖f z - g z‖ < ‖g z‖ := lt_trans (lt_of_le_of_lt hle hg) (hg_min z)
      exact (div_lt_one (norm_pos_iff.2 (hgU z))).2 hlt
    let δ : CirAlg := ⟨fun z => Complex.log (f z / g z), log_div_continuous hdiv⟩
    apply hfnV
    refine ⟨hg_h + δ, fun z => ?_⟩
    simp only [ContinuousMap.add_apply, δ, ContinuousMap.coe_mk, Complex.exp_add, hgh z]
    rw [Complex.exp_log (Complex.slitPlane_ne_zero (hdiv z)), mul_div_cancel₀ _ (hgU z)]
  let f₀ : CirAlg := ContinuousMap.const Circle Complex.I
  have hf₀_irr : f₀ ∈ irrationalElements CirAlg := by
    rw [mem_irrational_cir_iff]
    intro q z hq
    have him := congrArg Complex.im hq
    simp [f₀] at him
  have hf₀_V : f₀ ∈ V := by
    refine ⟨ContinuousMap.const Circle ((Real.pi / 2 : ℂ) * Complex.I), fun z => ?_⟩
    simp [f₀, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  let f₁ : CirAlg :=
    ⟨fun z => (Real.sqrt 2 : ℂ) * (z : ℂ),
      continuous_const.mul continuous_subtype_val⟩
  have hf₁_irr : f₁ ∈ irrationalElements CirAlg := by
    rw [mem_irrational_cir_iff]
    intro q z hq
    have hnorm := congrArg norm hq
    simp only [f₁, ContinuousMap.coe_mk, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Circle.norm_coe, mul_one, Complex.norm_ratCast] at hnorm
    have hsq : Real.sqrt 2 = |(q : ℝ)| := by
      rwa [abs_of_nonneg (Real.sqrt_nonneg 2)] at hnorm
    apply irrational_sqrt_two
    rcases abs_cases (q : ℝ) with ⟨hq_eq, _⟩ | ⟨hq_eq, _⟩
    · exact ⟨q, by linarith⟩
    · exact ⟨-q, by push_cast; linarith⟩
  have hf₁_U : f₁ ∈ U := by
    intro z hz
    have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.2 (by norm_num)
    rcases mul_eq_zero.1 hz with h | h
    · exact hsq h
    · exact Circle.coe_ne_zero z h
  have hf₁_not_V : f₁ ∉ V := by
    rintro ⟨h, hh⟩
    let φ : ℝ → ℂ := fun t => h (Circle.exp t) - ((Real.log (Real.sqrt 2) : ℂ) + t * Complex.I)
    have hφ_cont : Continuous φ :=
      (h.continuous.comp (Circle.exp.continuous)).sub
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    have hφ_exp : ∀ t : ℝ, Complex.exp (φ t) = 1 := by
      intro t
      have hexp := hh (Circle.exp t)
      change Complex.exp (h (Circle.exp t)) = (Real.sqrt 2 : ℂ) * (Circle.exp t : ℂ) at hexp
      have hce : (Circle.exp t : ℂ) = Complex.exp (t * Complex.I) := rfl
      rw [hce] at hexp
      have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      have hlog : Complex.exp (Real.log (Real.sqrt 2) : ℂ) = (Real.sqrt 2 : ℂ) := by
        rw [← Complex.ofReal_exp, Real.exp_log hpos]
      simp only [φ, Complex.exp_sub, Complex.exp_add, hexp, hlog]
      have hne : (Real.sqrt 2 : ℂ) * Complex.exp (↑t * Complex.I) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hpos.ne') (Complex.exp_ne_zero _)
      exact div_self hne
    have hφ_int : ∀ t : ℝ, ∃ k : ℤ, φ t = (k : ℂ) * (2 * Real.pi * Complex.I) :=
      fun t => Complex.exp_eq_one_iff.1 (hφ_exp t)
    let ψ : ℝ → ℝ := fun t => (φ t / (2 * Real.pi * Complex.I)).re
    have hψ_cont : Continuous ψ :=
      Complex.continuous_re.comp (hφ_cont.div_const _)
    have hψ_int : ∀ t : ℝ, ∃ k : ℤ, ψ t = k := by
      intro t
      obtain ⟨k, hk⟩ := hφ_int t
      refine ⟨k, ?_⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      simp [ψ, hk, mul_div_cancel_right₀ _ hpi]
    have hψ_eq : ψ (2 * Real.pi) = ψ 0 := by
      by_contra hne
      obtain ⟨k₀, hk₀⟩ := hψ_int 0
      obtain ⟨k₁, hk₁⟩ := hψ_int (2 * Real.pi)
      have hlt_or : k₀ < k₁ ∨ k₁ < k₀ := lt_or_gt_of_ne fun h => hne (by rw [hk₀, hk₁, h])
      have hhalf : ∃ m : ℤ, ∃ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ψ t = (m : ℝ) + 1 / 2 := by
        rcases hlt_or with hlt | hlt
        · have hmem : (k₀ : ℝ) + 1 / 2 ∈ Set.Icc (ψ 0) (ψ (2 * Real.pi)) := by
            rw [hk₀, hk₁]
            have hle : (k₀ : ℝ) + 1 ≤ k₁ := by exact_mod_cast hlt
            constructor <;> linarith
          obtain ⟨t, ht, hψt⟩ := intermediate_value_Icc (by positivity) hψ_cont.continuousOn hmem
          exact ⟨k₀, t, ht, hψt⟩
        · have hmem : (k₁ : ℝ) + 1 / 2 ∈ Set.Icc (ψ (2 * Real.pi)) (ψ 0) := by
            rw [hk₀, hk₁]
            have hle : (k₁ : ℝ) + 1 ≤ k₀ := by exact_mod_cast hlt
            constructor <;> linarith
          obtain ⟨t, ht, hψt⟩ := intermediate_value_Icc' (by positivity) hψ_cont.continuousOn hmem
          exact ⟨k₁, t, ht, hψt⟩
      obtain ⟨m, t, _, hψt⟩ := hhalf
      obtain ⟨k, hk⟩ := hψ_int t
      rw [hk] at hψt
      have : (2 * k : ℤ) = 2 * m + 1 := by
        have h2 : (2 * (k : ℝ)) = 2 * (m : ℝ) + 1 := by linarith
        exact_mod_cast h2
      omega
    have hφ_eq : φ (2 * Real.pi) = φ 0 := by
      obtain ⟨k₀, hk₀⟩ := hφ_int 0
      obtain ⟨k₁, hk₁⟩ := hφ_int (2 * Real.pi)
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk0' : ψ 0 = k₀ := by simp [ψ, hk₀, mul_div_cancel_right₀ _ hpi]
      have hk1' : ψ (2 * Real.pi) = k₁ := by simp [ψ, hk₁, mul_div_cancel_right₀ _ hpi]
      have hk_eq : k₁ = k₀ := by
        have : (k₁ : ℝ) = k₀ := by linarith [hψ_eq, hk0', hk1']
        exact_mod_cast this
      rw [hk₀, hk₁, hk_eq]
    have hexp_eq : Circle.exp (2 * Real.pi) = Circle.exp 0 := by
      ext
      change Complex.exp (↑(2 * Real.pi) * Complex.I) = Complex.exp (↑(0 : ℝ) * Complex.I)
      simp [Complex.exp_two_pi_mul_I]
    have hsub : φ (2 * Real.pi) - φ 0 = -(2 * Real.pi * Complex.I) := by
      simp only [φ, hexp_eq]
      push_cast
      ring
    rw [hφ_eq, sub_self] at hsub
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact hpi (neg_eq_zero.1 hsub.symm)
  intro hconn
  have hdisj : irrationalElements CirAlg ∩ (V ∩ W) = ∅ := by
    ext f
    simp [W]
  have hcov : irrationalElements CirAlg ⊆ V ∪ W := by
    intro f hf
    by_cases hfV : f ∈ V
    · exact Or.inl hfV
    · exact Or.inr ⟨hirr_sub hf, hfV⟩
  have h1 : (irrationalElements CirAlg ∩ V).Nonempty := ⟨f₀, hf₀_irr, hf₀_V⟩
  have h2 : (irrationalElements CirAlg ∩ W).Nonempty := ⟨f₁, hf₁_irr, hf₁_U, hf₁_not_V⟩
  have hne := hconn.isPreconnected V W hV_open hW_open hcov h1 h2
  rw [hdisj] at hne
  exact hne.ne_empty rfl

end Part1

section Part2

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

private lemma mem_irrational_mat2_iff (M : Mat2) :
    M ∈ irrationalElements Mat2 ↔ ∀ q : ℚ, (M - (q : ℂ) • 1).det ≠ 0 := by
  constructor
  · intro hM q hdet
    apply hM q
    rw [spectrum.mem_iff]
    intro hu
    have hu' : IsUnit (M - (q : ℂ) • 1) := by
      have hneg := hu.neg
      simpa [Algebra.algebraMap_eq_smul_one, neg_sub] using hneg
    rw [Matrix.isUnit_iff_isUnit_det] at hu'
    exact hu'.ne_zero hdet
  · intro hM q hmem
    rw [spectrum.mem_iff] at hmem
    apply hmem
    have hu : IsUnit (M - (q : ℂ) • 1) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hM q))
    have hu' := hu.neg
    simpa [Algebra.algebraMap_eq_smul_one, neg_sub] using hu'

private lemma path_to_I (z : ℂ) (hz : ∀ q : ℚ, z ≠ (q : ℂ)) :
    JoinedIn {w : ℂ | ∀ q : ℚ, w ≠ (q : ℂ)} z Complex.I := by
  let S : Set ℂ := {w : ℂ | ∀ q : ℚ, w ≠ (q : ℂ)}
  have join_seg : ∀ a b : ℂ,
      (∀ t : unitInterval, (1 - (t : ℝ)) • a + (t : ℝ) • b ∈ S) → JoinedIn S a b := by
    intro a b hseg
    refine ⟨⟨⟨fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b, ?_⟩, by simp, by simp⟩, hseg⟩
    exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  by_cases hpos : 0 < z.im
  · refine join_seg z Complex.I fun t q hq => ?_
    have him := congrArg Complex.im hq
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.I_im, mul_one, Complex.ratCast_im] at him
    by_cases ht1 : (t : ℝ) = 1
    · simp [ht1] at him
    · have hmul : 0 < (1 - (t : ℝ)) * z.im := mul_pos (sub_pos.2 (lt_of_le_of_ne t.2.2 ht1)) hpos
      linarith [t.2.1]
  · by_cases hzero : z.im = 0
    · refine join_seg z (z + Complex.I) (fun t q hq => ?_) |>.trans
        (join_seg (z + Complex.I) Complex.I fun t q hq => ?_)
      · by_cases ht0 : (t : ℝ) = 0
        · simp only [ht0, sub_zero, one_smul, zero_smul, add_zero] at hq
          exact hz q hq
        · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
          have him := congrArg Complex.im hq
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, Complex.I_im, hzero, mul_zero,
            Complex.ratCast_im] at him
          linarith
      · have him := congrArg Complex.im hq
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, Complex.I_im, hzero, add_zero, mul_one,
          Complex.ratCast_im] at him
        linarith [t.2.1, t.2.2]
    · have hneg : z.im < 0 := lt_of_le_of_ne (not_lt.1 hpos) hzero
      let z₁ : ℂ := (Real.sqrt 2 : ℂ) + z.im * Complex.I
      let z₂ : ℂ := (Real.sqrt 2 : ℂ) + Complex.I
      have p1 : JoinedIn S z z₁ := join_seg z z₁ fun t q hq => by
        have him := congrArg Complex.im hq
        simp only [z₁, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, Complex.I_im, mul_one, Complex.ratCast_im] at him
        linarith
      have p2 : JoinedIn S z₁ z₂ := join_seg z₁ z₂ fun t q hq => by
        have hre := congrArg Complex.re hq
        simp only [z₁, z₂, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, Complex.I_re, zero_mul, Complex.ratCast_re] at hre
        have hsq : Real.sqrt 2 = (q : ℝ) := by linarith
        exact irrational_sqrt_two ⟨q, hsq.symm⟩
      have p3 : JoinedIn S z₂ Complex.I := join_seg z₂ Complex.I fun t q hq => by
        have him := congrArg Complex.im hq
        simp only [z₂, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, Complex.I_im, mul_one, Complex.ratCast_im] at him
        linarith [t.2.1, t.2.2]
      exact p1.trans (p2.trans p3)

lemma part2_connected :
    IsConnected (irrationalElements Mat2) := by
  let S : Set Mat2 := irrationalElements Mat2
  let M₀ : Mat2 := Complex.I • (1 : Mat2)
  have hM₀ : M₀ ∈ S := by
    rw [mem_irrational_mat2_iff]
    intro q
    have hdet : (M₀ - (q : ℂ) • (1 : Mat2)).det = (Complex.I - (q : ℂ)) ^ 2 := by
      simp [M₀, Matrix.det_fin_two]
      ring
    rw [hdet]
    apply pow_ne_zero
    intro h
    have him := congrArg Complex.im (sub_eq_zero.1 h)
    simp at him
  suffices hpath : IsPathConnected S from hpath.isConnected
  refine ⟨M₀, hM₀, fun M hM => ?_⟩
  -- Find an eigenvalue l₁ via quadratic polynomial X^2 - tr(M)*X + det(M)
  let p : Polynomial ℂ :=
    Polynomial.X ^ 2 - Polynomial.C (M 0 0 + M 1 1) * Polynomial.X + Polynomial.C M.det
  have hp_deg : p.degree ≠ 0 := by
    have hc2 : p.coeff 2 = 1 := by simp [p]
    intro h0
    have hc := Polynomial.degree_le_zero_iff.1 (le_of_eq h0)
    have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff 2) hc
    simp [hc2] at hcoeff
  obtain ⟨l₁, hl₁⟩ := IsAlgClosed.exists_root p hp_deg
  have hdet_zero : (M - l₁ • (1 : Mat2)).det = 0 := by
    have hev : Polynomial.eval l₁ p = 0 := hl₁
    simp only [p, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C] at hev
    rw [Matrix.det_fin_two] at hev ⊢
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, mul_zero, mul_one, sub_zero]
    linear_combination hev
  obtain ⟨v, hv_ne, hv_eig⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet_zero
  have hv_mul : Matrix.mulVec M v = l₁ • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv_eig
    exact sub_eq_zero.1 hv_eig
  let P : Mat2 := !![v 0, -(star (v 1)); v 1, star (v 0)]
  have hP_det : P.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [P, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have hnorm : v 0 * star (v 0) - -(star (v 1)) * v 1 =
        ((Complex.normSq (v 0) + Complex.normSq (v 1) : ℝ) : ℂ) := by
      simp [Complex.mul_conj, Complex.conj_mul', Complex.normSq_eq_norm_sq]
    rw [hnorm, Complex.ofReal_ne_zero]
    have hpos : 0 < Complex.normSq (v 0) + Complex.normSq (v 1) := by
      have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hv_ne
        ext i
        fin_cases i <;> simp [h.1, h.2]
      rcases hv01 with h0 | h1
      · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.2 h0) (Complex.normSq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.2 h1)
    exact hpos.ne'
  let uP : Mat2ˣ := (Matrix.isUnit_iff_isUnit_det P).2 (isUnit_iff_ne_zero.2 hP_det) |>.unit
  let Q : Mat2 := (uP⁻¹ : Mat2ˣ)
  have hQP : Q * P = 1 := uP.inv_mul
  have hPQ : P * Q = 1 := uP.mul_inv
  let T : Mat2 := Q * M * P
  have hMT : P * T * Q = M := by
    calc P * (Q * M * P) * Q = (P * Q) * M * (P * Q) := by simp [Matrix.mul_assoc]
      _ = M := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
  have hT_col : Matrix.mulVec T ![1, 0] = l₁ • ![1, 0] := by
    have hPv : Matrix.mulVec P ![1, 0] = v := by
      ext i
      fin_cases i <;> simp [P, Matrix.mulVec, dotProduct]
    have hQv : Matrix.mulVec Q v = ![1, 0] := by
      rw [← hPv, Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
    calc Matrix.mulVec T ![1, 0] =
          Matrix.mulVec Q (Matrix.mulVec M (Matrix.mulVec P ![1, 0])) := by
          dsimp only [T]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = Matrix.mulVec Q (Matrix.mulVec M v) := by rw [hPv]
      _ = Matrix.mulVec Q (l₁ • v) := by rw [hv_mul]
      _ = l₁ • (Matrix.mulVec Q v) := Matrix.mulVec_smul Q l₁ v
      _ = l₁ • ![1, 0] := by rw [hQv]
  have hT00 : T 0 0 = l₁ := by
    have h0 := congrFun hT_col 0
    simpa [Matrix.mulVec, dotProduct] using h0
  have hT10 : T 1 0 = 0 := by
    have h1 := congrFun hT_col 1
    simpa [Matrix.mulVec, dotProduct] using h1
  let l₂ : ℂ := T 1 1
  let b : ℂ := T 0 1
  have hT_form : T = !![l₁, b; 0, l₂] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hT00, hT10, b, l₂]
  have hdet_conj : ∀ (A : Mat2) (q : ℚ),
      (P * A * Q - (q : ℂ) • (1 : Mat2)).det = (A - (q : ℂ) • (1 : Mat2)).det := by
    intro A q
    have h1 : P * A * Q - (q : ℂ) • (1 : Mat2) = P * (A - (q : ℂ) • (1 : Mat2)) * Q := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hPQ]
    rw [h1, Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm (A - (q : ℂ) • 1).det Q.det,
      ← mul_assoc, ← Matrix.det_mul, hPQ, Matrix.det_one, one_mul]
  have hM_irr : ∀ q : ℚ, (M - (q : ℂ) • (1 : Mat2)).det ≠ 0 := (mem_irrational_mat2_iff M).1 hM
  have hl_irr : (∀ q : ℚ, l₁ ≠ (q : ℂ)) ∧ (∀ q : ℚ, l₂ ≠ (q : ℂ)) := by
    have hprod : ∀ q : ℚ, (l₁ - (q : ℂ)) * (l₂ - (q : ℂ)) ≠ 0 := by
      intro q
      have h1 := hM_irr q
      rw [← hMT, hdet_conj T q, hT_form, Matrix.det_fin_two] at h1
      simpa using h1
    exact ⟨fun q hq => hprod q (by simp [hq]), fun q hq => hprod q (by simp [hq])⟩
  let D : Mat2 := !![l₁, 0; 0, l₂]
  let D₀ : Mat2 := P * D * Q
  have hpath1 : JoinedIn S M D₀ := by
    have hcont1 : Continuous (fun t : unitInterval => (!![l₁, (1 - (t : ℂ)) * b; 0, l₂] : Mat2)) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      fin_cases i <;> fin_cases j
      · exact continuous_const
      · exact ((continuous_const.sub Complex.continuous_ofReal).mul continuous_const).comp
          continuous_subtype_val
      · exact continuous_const
      · exact continuous_const
    refine ⟨⟨⟨fun t => P * !![l₁, (1 - (t : ℂ)) * b; 0, l₂] * Q,
        (continuous_const.mul hcont1).mul continuous_const⟩, ?_, ?_⟩, ?_⟩
    · simp [← hT_form, hMT]
    · simp [D₀, D]
    · intro t
      rw [mem_irrational_mat2_iff]
      intro q
      change (P * !![l₁, (1 - (t : ℂ)) * b; 0, l₂] * Q - (q : ℂ) • (1 : Mat2)).det ≠ 0
      rw [hdet_conj, Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, mul_one, mul_zero,
        sub_zero]
      exact mul_ne_zero (sub_ne_zero.2 (hl_irr.1 q)) (sub_ne_zero.2 (hl_irr.2 q))
  obtain ⟨γ₁, hγ₁⟩ := path_to_I l₁ hl_irr.1
  obtain ⟨γ₂, hγ₂⟩ := path_to_I l₂ hl_irr.2
  have hpath2 : JoinedIn S D₀ M₀ := by
    have hcont2 : Continuous (fun t : unitInterval => (!![γ₁ t, 0; 0, γ₂ t] : Mat2)) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      fin_cases i <;> fin_cases j
      · exact γ₁.continuous
      · exact continuous_const
      · exact continuous_const
      · exact γ₂.continuous
    refine ⟨⟨⟨fun t => P * !![γ₁ t, 0; 0, γ₂ t] * Q,
        (continuous_const.mul hcont2).mul continuous_const⟩, ?_, ?_⟩, ?_⟩
    · simp [D₀, D]
    · have hI : !![Complex.I, (0 : ℂ); 0, Complex.I] = M₀ := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [M₀]
      change P * !![γ₁ 1, 0; 0, γ₂ 1] * Q = M₀
      simp only [γ₁.target, γ₂.target, hI]
      change P * (Complex.I • (1 : Mat2)) * Q = Complex.I • (1 : Mat2)
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPQ]
    · intro t
      rw [mem_irrational_mat2_iff]
      intro q
      change (P * !![γ₁ t, 0; 0, γ₂ t] * Q - (q : ℂ) • (1 : Mat2)).det ≠ 0
      rw [hdet_conj, Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, mul_one, mul_zero,
        sub_zero]
      exact mul_ne_zero (sub_ne_zero.2 (hγ₁ t q)) (sub_ne_zero.2 (hγ₂ t q))
  exact (hpath1.trans hpath2).symm

end Part2

end

end OMA.P504689

theorem OMA.solution : type_of% @OMA.S_mo_504689.main :=
  ⟨⟨C(Circle, ℂ), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      OMA.P504689.part1_disconnected⟩,
   OMA.P504689.part2_connected⟩
