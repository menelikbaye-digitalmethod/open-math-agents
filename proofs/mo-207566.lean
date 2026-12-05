import OMAStatements.S_mo_207566
import Mathlib

namespace OMA.P_mo_207566

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

/-- periodic smooth cutoff: zero near the integers, one away from them -/
noncomputable def kap (s x : ℝ) : ℝ :=
  Real.smoothTransition (Real.sin (Real.pi * x) ^ 2 / s - 1)

lemma kap_contDiff (s : ℝ) : ContDiff ℝ ∞ (kap s) := by
  unfold kap
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

lemma kap_periodic (s x : ℝ) : kap s (x + 1) = kap s x := by
  unfold kap
  rw [mul_add, mul_one, Real.sin_add_pi]
  simp

lemma kap_nonneg (s x : ℝ) : 0 ≤ kap s x := Real.smoothTransition.nonneg _

lemma kap_le_one (s x : ℝ) : kap s x ≤ 1 := Real.smoothTransition.le_one _

lemma kap_zero {s x : ℝ} (hs : 0 < s) (h : Real.sin (Real.pi * x) ^ 2 ≤ s) : kap s x = 0 := by
  unfold kap
  apply Real.smoothTransition.zero_of_nonpos
  rw [sub_nonpos, div_le_one hs]
  exact h

lemma kap_one {s x : ℝ} (hs : 0 < s) (h : 2 * s ≤ Real.sin (Real.pi * x) ^ 2) : kap s x = 1 := by
  unfold kap
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le, le_div_iff₀ hs]
  linarith

/-- periodization of a function on the line -/
noncomputable def per (s : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  u 0 + kap s x * (u (Int.fract x) - u 0)

lemma per_periodic (s : ℝ) (u : ℝ → ℝ) (x : ℝ) : per s u (x + 1) = per s u x := by
  unfold per
  rw [kap_periodic, Int.fract_add_one]

lemma per_contDiff {s : ℝ} (hs : 0 < s) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (per s u) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : Int.fract x = 0
  · have hxe : x = (⌊x⌋ : ℝ) := by
      have := Int.floor_add_fract x
      rw [hx, add_zero] at this
      exact this.symm
    have h0 : Real.sin (Real.pi * x) ^ 2 < s := by
      rw [hxe, mul_comm, Real.sin_int_mul_pi]
      simpa using hs
    have hc : Continuous fun y : ℝ => Real.sin (Real.pi * y) ^ 2 := by fun_prop
    have hev : ∀ᶠ y in 𝓝 x, Real.sin (Real.pi * y) ^ 2 < s :=
      (isOpen_lt hc continuous_const).mem_nhds h0
    refine (contDiffAt_const (c := u 0)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with y hy
    simp [per, kap_zero hs hy.le]
  · have hpos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hx)
    have hmem : x ∈ Ioo (⌊x⌋ : ℝ) (⌊x⌋ + 1) := by
      constructor
      · have := Int.floor_add_fract x
        linarith
      · exact Int.lt_floor_add_one x
    have hev : ∀ᶠ y in 𝓝 x, y ∈ Ioo (⌊x⌋ : ℝ) (⌊x⌋ + 1) := isOpen_Ioo.mem_nhds hmem
    have hsm : ContDiffAt ℝ ∞ (fun y : ℝ => u 0 + kap s y * (u (y - ⌊x⌋) - u 0)) x := by
      have h1 : ContDiff ℝ ∞ (fun y : ℝ => u (y - ⌊x⌋)) :=
        hu.comp (contDiff_id.sub contDiff_const)
      exact (contDiff_const.add ((kap_contDiff s).mul (h1.sub contDiff_const))).contDiffAt
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [hev] with y hy
    have hfl : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩
    simp [per, Int.fract, hfl]

/-- the bad sets near the integers -/
def bad (j : ℕ) : Set ℝ := {x | x ∈ Ioo (0 : ℝ) 1 ∧ Real.sin (Real.pi * x) ^ 2 < 2 / (j + 1)}

lemma bad_meas (j : ℕ) : MeasurableSet (bad j) := by
  have hc : Continuous fun y : ℝ => Real.sin (Real.pi * y) ^ 2 := by fun_prop
  exact measurableSet_Ioo.inter (isOpen_lt hc continuous_const).measurableSet

lemma bad_anti : Antitone bad := by
  intro i j hij x hx
  refine ⟨hx.1, hx.2.trans_le ?_⟩
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  apply div_le_div_of_nonneg_left <;> first | positivity | linarith

lemma bad_inter : ⋂ j, bad j = ∅ := by
  ext x
  simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · have hpos : 0 < Real.sin (Real.pi * x) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · exact mul_pos Real.pi_pos hx.1
      · have := mul_lt_mul_of_pos_left hx.2 Real.pi_pos
        simpa using this
    have h2 : 0 < Real.sin (Real.pi * x) ^ 2 := by positivity
    obtain ⟨j, hj⟩ := exists_nat_gt (2 / Real.sin (Real.pi * x) ^ 2)
    refine ⟨j, fun h => ?_⟩
    have h3 := h.2
    rw [div_lt_iff₀ h2] at hj
    rw [lt_div_iff₀ (by positivity)] at h3
    nlinarith
  · exact ⟨0, fun h => hx h.1⟩

/-- smooth periodic functions are dense in L2 of a finite measure carried by [0,1) -/
lemma core (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ρ (Ico (0 : ℝ) 1)ᶜ = 0) (F : ℝ → ℝ)
    (hF : MemLp F 2 ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ (∀ x, v (x + 1) = v x) ∧
      eLpNorm (F - v) 2 ρ ≤ ENNReal.ofReal ε := by
  obtain ⟨u, hu1, hu2, hu3⟩ :=
    hF.exist_eLpNorm_sub_le (by norm_num) (by norm_num) (half_pos hε)
  obtain ⟨B, hB⟩ := hu2.continuous.bounded_above_of_compact_support hu1
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have ht : Tendsto (ρ ∘ bad) atTop (𝓝 (ρ (⋂ n, bad n))) :=
    tendsto_measure_iInter_atTop (fun j => (bad_meas j).nullMeasurableSet) bad_anti
      ⟨0, measure_ne_top _ _⟩
  rw [bad_inter, measure_empty] at ht
  have ht2 : Tendsto (fun j => ‖2 * B‖ₑ * (ρ (bad j)) ^ (1 / (2 : ℝ≥0∞).toReal)) atTop
      (𝓝 (‖2 * B‖ₑ * (0 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞).toReal))) := by
    apply ENNReal.Tendsto.const_mul
    · exact (ENNReal.continuous_rpow_const.tendsto _).comp ht
    · right
      exact enorm_ne_top
  have hz : ‖2 * B‖ₑ * (0 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞).toReal) = 0 := by simp
  rw [hz] at ht2
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := by
    rw [ENNReal.ofReal_pos]
    exact half_pos hε
  obtain ⟨j, hj⟩ := (ht2.eventually (ge_mem_nhds hpos)).exists
  have hs : (0 : ℝ) < 1 / (j + 1) := by positivity
  refine ⟨per (1 / (j + 1)) u, per_contDiff hs hu2, per_periodic _ _, ?_⟩
  have hsplit : F - per (1 / (j + 1)) u = (F - u) + (u - per (1 / (j + 1)) u) := by
    ext x
    simp
  have hcont : Continuous (per (1 / (j + 1)) u) := (per_contDiff hs hu2).continuous
  have hae : ∀ᵐ x ∂ρ, x ∈ Ico (0 : ℝ) 1 := by
    rw [ae_iff]
    exact hρ
  have hsecond : eLpNorm (u - per (1 / (j + 1)) u) 2 ρ ≤ ENNReal.ofReal (ε / 2) := by
    refine le_trans ?_ hj
    refine le_trans ?_ (eLpNorm_indicator_const_le (2 * B) 2)
    apply eLpNorm_mono_ae
    filter_upwards [hae] with x hx
    have hfr : Int.fract x = x := Int.fract_eq_self.2 hx
    have hval : (u - per (1 / (j + 1)) u) x = (1 - kap (1 / (j + 1)) x) * (u x - u 0) := by
      simp only [Pi.sub_apply, per, hfr]
      ring
    rw [hval]
    by_cases hb : x ∈ bad j
    · rw [indicator_of_mem hb, norm_mul]
      have h1 : ‖1 - kap (1 / ((j : ℝ) + 1)) x‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [kap_nonneg (1 / ((j : ℝ) + 1)) x, kap_le_one (1 / ((j : ℝ) + 1)) x]
      have h2 : ‖u x - u 0‖ ≤ 2 * B := by
        calc ‖u x - u 0‖ ≤ ‖u x‖ + ‖u 0‖ := norm_sub_le _ _
          _ ≤ 2 * B := by linarith [hB x, hB 0]
      calc ‖1 - kap (1 / ((j : ℝ) + 1)) x‖ * ‖u x - u 0‖ ≤ 1 * (2 * B) :=
            mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = 2 * B := one_mul _
        _ ≤ ‖2 * B‖ := le_abs_self _
    · rw [indicator_of_notMem hb, norm_zero]
      apply le_of_eq
      rw [norm_eq_zero]
      rcases eq_or_lt_of_le hx.1 with h0 | h0
      · rw [← h0]
        simp
      · have hk : kap (1 / ((j : ℝ) + 1)) x = 1 := by
          apply kap_one hs
          have : ¬ Real.sin (Real.pi * x) ^ 2 < 2 / ((j : ℝ) + 1) := fun h => hb ⟨⟨h0, hx.2⟩, h⟩
          rw [not_lt] at this
          calc 2 * (1 / ((j : ℝ) + 1)) = 2 / ((j : ℝ) + 1) := by ring
            _ ≤ _ := this
        rw [hk]
        simp
  rw [hsplit]
  calc eLpNorm ((F - u) + (u - per (1 / (j + 1)) u)) 2 ρ
      ≤ eLpNorm (F - u) 2 ρ + eLpNorm (u - per (1 / (j + 1)) u) 2 ρ :=
        eLpNorm_add_le (hF.1.sub hu2.continuous.aestronglyMeasurable)
          (hu2.continuous.sub hcont).aestronglyMeasurable (by norm_num)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hu3 hsecond
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

open scoped Convolution

/-- mollification of a periodic Hoelder function -/
lemma moll (g : ℝ → ℝ) (hper : ∀ x, g (x + 1) = g x) (C α : ℝ) (hα : 0 < α)
    (hC : ∀ x y : ℝ, |g x - g y| ≤ C * |x - y| ^ α) {η : ℝ} (hη : 0 < η) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ x, G (x + 1) = G x) ∧
      (∀ x, |G x - g x| ≤ C * η ^ α) ∧
      ∀ x y, |(G x - g x) - (G y - g y)| ≤ 2 * C * |x - y| ^ α := by
  have hC0 : 0 ≤ C := by
    have := hC 0 1
    simp at this
    exact (abs_nonneg _).trans this
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun y : ℝ => C * |y - x| ^ α) (𝓝 x) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ => C * |y - x| ^ α) :=
        continuous_const.mul (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hα.le))
      simpa [Real.zero_rpow hα.ne'] using hc.tendsto x
    exact squeeze_zero (fun _ => dist_nonneg) (fun y => by rw [Real.dist_eq]; exact hC y x) h1
  let φ : ContDiffBump (0 : ℝ) := ⟨η / 2, η, half_pos hη, half_lt_self hη⟩
  have hρc : Continuous (φ.normed volume) := φ.continuous_normed
  have hρs : HasCompactSupport (φ.normed volume) := φ.hasCompactSupport_normed
  have hint : ∀ a : ℝ, Integrable (fun t => φ.normed volume t * g (a - t)) := fun a =>
    (hρc.mul (hgc.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hρs.mul_right
  have hconv : ∀ (k : ℝ → ℝ) (x : ℝ),
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k) x
        = ∫ t, φ.normed volume t * k (x - t) := fun k x => by
    simp [convolution_def]
  refine ⟨φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g, ?_, ?_, ?_, ?_⟩
  · exact hρs.contDiff_convolution_left _ φ.contDiff_normed hgc.locallyIntegrable
  · intro x
    rw [hconv, hconv]
    congr 1
    ext t
    rw [show x + 1 - t = x - t + 1 by ring, hper]
  · intro x
    have := φ.dist_normed_convolution_le (μ := volume) (g := g) (x₀ := x) (ε := C * η ^ α)
      hgc.aestronglyMeasurable (fun y hy => ?_)
    · rw [Real.dist_eq] at this
      exact this
    · rw [Real.dist_eq]
      refine (hC y x).trans ?_
      apply mul_le_mul_of_nonneg_left _ hC0
      apply Real.rpow_le_rpow (abs_nonneg _) _ hα.le
      have : dist y x < η := hy
      rw [Real.dist_eq] at this
      exact this.le
  · intro x y
    have hk : Continuous fun z : ℝ => g z - g (z + (y - x)) :=
      hgc.sub (hgc.comp (continuous_id.add continuous_const))
    have := φ.dist_normed_convolution_le (μ := volume) (g := fun z : ℝ => g z - g (z + (y - x)))
      (x₀ := x) (ε := 2 * C * |x - y| ^ α) hk.aestronglyMeasurable (fun z hz => ?_)
    · rw [Real.dist_eq, hconv] at this
      have he : (∫ t, φ.normed volume t * (g (x - t) - g (x - t + (y - x))))
          = (∫ t, φ.normed volume t * g (x - t)) - ∫ t, φ.normed volume t * g (y - t) := by
        rw [← integral_sub (hint x) (hint y)]
        congr 1
        ext t
        rw [show x - t + (y - x) = y - t by ring]
        ring
      rw [he, show x + (y - x) = y by ring] at this
      rw [hconv, hconv]
      have e2 : (∫ t, φ.normed volume t * g (x - t)) - g x
          - ((∫ t, φ.normed volume t * g (y - t)) - g y)
          = (∫ t, φ.normed volume t * g (x - t)) - (∫ t, φ.normed volume t * g (y - t))
            - (g x - g y) := by ring
      rw [e2]
      exact this
    · rw [Real.dist_eq]
      have h1 := hC z (z + (y - x))
      have h2 := hC x (x + (y - x))
      rw [show z - (z + (y - x)) = x - y by ring] at h1
      rw [show x - (x + (y - x)) = x - y by ring] at h2
      calc |g z - g (z + (y - x)) - (g x - g (x + (y - x)))|
          ≤ |g z - g (z + (y - x))| + |g x - g (x + (y - x))| := abs_sub _ _
        _ ≤ 2 * C * |x - y| ^ α := by linarith

/-- an explicit smooth map of the line into [0,1] fixing 0 and 1 -/
noncomputable def T (y : ℝ) : ℝ := 2 * y ^ 2 / (1 + y ^ 4)

lemma T_contDiff : ContDiff ℝ ∞ T := by
  unfold T
  exact ContDiff.div (by fun_prop) (by fun_prop) (fun y => by positivity)

lemma T_nonneg (y : ℝ) : 0 ≤ T y := by unfold T; positivity

lemma T_le_one (y : ℝ) : T y ≤ 1 := by
  unfold T
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (y ^ 2 - 1)]

lemma T_le (y : ℝ) : T y ≤ 2 * |y| := by
  unfold T
  rw [div_le_iff₀ (by positivity)]
  have h1 : |y| ≤ 1 + y ^ 4 := by
    have h4 : y ^ 4 = |y| ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
    rw [h4]
    nlinarith [sq_nonneg (|y| ^ 2 - 1 / 2), sq_nonneg (|y| - 1 / 2)]
  have h2 : y ^ 2 = |y| * |y| := by rw [← sq, sq_abs]
  rw [h2]
  nlinarith [abs_nonneg y, mul_nonneg (abs_nonneg y) (sub_nonneg.2 h1)]

lemma one_sub_T_le (y : ℝ) : 1 - T y ≤ 2 * |y - 1| := by
  have hpos : 0 < 1 + y ^ 4 := by positivity
  have h1 : 1 - T y ≤ 4 * (y - 1) ^ 2 := by
    have e : 1 - T y = (1 - y ^ 2) ^ 2 / (1 + y ^ 4) := by
      unfold T
      field_simp
      ring
    rw [e, div_le_iff₀ hpos]
    have h : 0 ≤ 4 + 4 * y ^ 4 - (1 + y) ^ 2 := by
      nlinarith [sq_nonneg (2 * y ^ 2 - 1 / 2), sq_nonneg (y - 1)]
    nlinarith [mul_nonneg (sq_nonneg (y - 1)) h]
  have h2 : 1 - T y ≤ 1 := by linarith [T_nonneg y]
  by_cases hy : |y - 1| ≤ 1 / 2
  · nlinarith [abs_nonneg (y - 1), sq_abs (y - 1)]
  · rw [not_le] at hy
    linarith

lemma per_bdd (h : ℝ → ℝ) (hc : Continuous h) (hp : ∀ x, h (x + 1) = h x) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x, |h x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hc.continuousOn
  refine ⟨|M| + 1, by linarith [abs_nonneg M], fun x => ?_⟩
  have hP : Function.Periodic h 1 := hp
  have e : h (Int.fract x) = h x := by
    have := hP.sub_int_mul_eq (x := x) ⌊x⌋
    rw [mul_one] at this
    exact this
  rw [← e]
  have := hM (Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  rw [Real.norm_eq_abs] at this
  linarith [le_abs_self M]

/-- one approximation step -/
lemma step (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Ico (0 : ℝ) 1)ᶜ = 0)
    (hsing : μ ⟂ₘ volume) (α β : ℝ) (hβ : 0 < β) (hβα : β < α) (hα1 : α ≤ 1)
    (f g : ℝ → ℝ) (hf : MemLp f 2 μ) (hg : ∀ x, g (x + 1) = g x) (C : ℝ)
    (hC : ∀ x y : ℝ, |g x - g y| ≤ C * |x - y| ^ α) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, φ (x + 1) = φ x) ∧
      eLpNorm (fun x => deriv φ x - f x) 2 μ ≤ ENNReal.ofReal ε ∧
      ∀ x y : ℝ, |φ x - g x| ≤ ε ∧ |(φ x - g x) - (φ y - g y)| ≤ ε * |x - y| ^ β := by
  have hC0 : 0 ≤ C := by
    have := hC 0 1
    simp at this
    exact (abs_nonneg _).trans this
  have hα : 0 < α := hβ.trans hβα
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = ε / 2 := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact half_pos hε
  -- the mollification scale
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = α - β := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = e / (2 * C + 1) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hCq : 2 * C * q ≤ e := by
    rw [hq, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = min 1 (q ^ γ⁻¹) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hηd]; exact lt_min one_pos (Real.rpow_pos_of_pos hq0 _)
  have hη1 : η ≤ 1 := by rw [hηd]; exact min_le_left _ _
  have hηγ : η ^ γ ≤ q := by
    calc η ^ γ ≤ (q ^ γ⁻¹) ^ γ :=
          Real.rpow_le_rpow hη0.le (by rw [hηd]; exact min_le_right _ _) hγ0.le
      _ = q := Real.rpow_inv_rpow hq0.le hγ0.ne'
  have hηα : η ^ α ≤ η ^ γ :=
    Real.rpow_le_rpow_of_exponent_ge hη0 hη1 (by rw [hγ]; linarith)
  have hηγ0 : 0 ≤ η ^ γ := (Real.rpow_pos_of_pos hη0 _).le
  have hCη : 2 * C * η ^ γ ≤ e := le_trans (by nlinarith) hCq
  obtain ⟨G, hGs, hGp, hG1, hG2⟩ := moll g hg C α hα hC hη0
  have hGsup : ∀ x, |G x - g x| ≤ e := fun x => by
    have h1 := hG1 x
    have h2 : C * η ^ α ≤ C * η ^ γ := mul_le_mul_of_nonneg_left hηα hC0
    have h3 : 0 ≤ C * η ^ γ := mul_nonneg hC0 hηγ0
    linarith
  have hGhol : ∀ x y, |(G x - g x) - (G y - g y)| ≤ e * |x - y| ^ β := by
    intro x y
    rcases eq_or_lt_of_le (abs_nonneg (x - y)) with hd | hd
    · have hxy : x = y := by
        have := abs_eq_zero.1 hd.symm
        linarith
      rw [hxy]
      simp only [sub_self, abs_zero]
      positivity
    · have hsplit : ∀ t : ℝ, 0 < t → t ^ α = t ^ β * t ^ γ := fun t ht => by
        rw [← Real.rpow_add ht, hγ]
        congr 1
        ring
      have hdβ : 0 < |x - y| ^ β := Real.rpow_pos_of_pos hd _
      rcases le_or_gt |x - y| η with hle | hgt
      · have h1 := hG2 x y
        rw [hsplit _ hd] at h1
        have h2 : |x - y| ^ γ ≤ η ^ γ := Real.rpow_le_rpow hd.le hle hγ0.le
        calc |(G x - g x) - (G y - g y)| ≤ 2 * C * (|x - y| ^ β * |x - y| ^ γ) := h1
          _ ≤ 2 * C * (|x - y| ^ β * η ^ γ) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul_of_nonneg_left h2 hdβ.le
          _ = (2 * C * η ^ γ) * |x - y| ^ β := by ring
          _ ≤ e * |x - y| ^ β := mul_le_mul_of_nonneg_right hCη hdβ.le
      · have h1 : |(G x - g x) - (G y - g y)| ≤ 2 * (C * η ^ α) := by
          calc |(G x - g x) - (G y - g y)| ≤ |G x - g x| + |G y - g y| := abs_sub _ _
            _ ≤ 2 * (C * η ^ α) := by linarith [hG1 x, hG1 y]
        rw [hsplit _ hη0] at h1
        have h2 : η ^ β ≤ |x - y| ^ β := Real.rpow_le_rpow hη0.le hgt.le hβ.le
        calc |(G x - g x) - (G y - g y)| ≤ 2 * (C * (η ^ β * η ^ γ)) := h1
          _ = (2 * C * η ^ γ) * η ^ β := by ring
          _ ≤ (2 * C * η ^ γ) * |x - y| ^ β :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ e * |x - y| ^ β := mul_le_mul_of_nonneg_right hCη hdβ.le
  -- first approximation of f
  obtain ⟨v1, hv1s, hv1p, hv1⟩ := core μ hμ f hf he0
  have hG' : ContDiff ℝ ∞ (deriv G) := (contDiff_infty_iff_deriv.1 hGs).2
  have hGd : Differentiable ℝ G := (contDiff_infty_iff_deriv.1 hGs).1
  have hG'p : ∀ x, deriv G (x + 1) = deriv G x := fun x => by
    rw [← deriv_comp_add_const]
    simp only [hGp]
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, D = fun x => v1 x - deriv G x := ⟨_, rfl⟩
  have hDs : ContDiff ℝ ∞ D := by rw [hD]; exact hv1s.sub hG'
  have hDp : ∀ x, D (x + 1) = D x := fun x => by rw [hD]; simp only [hv1p, hG'p]
  obtain ⟨M, hM1, hM⟩ := per_bdd D hDs.continuous hDp
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
  -- the length scale and the accuracy
  have h1β : 0 < 1 - β := by linarith
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (e / (2 * M)) ^ (1 - β)⁻¹ := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; exact Real.rpow_pos_of_pos (by positivity) _
  have hlβ : 2 * M * l ^ (1 - β) = e := by
    rw [hl, Real.rpow_inv_rpow (by positivity) h1β.ne']
    field_simp
  have hlβ0 : 0 < l ^ β := Real.rpow_pos_of_pos hl0 _
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = min (1 / 2) (min (e / (4 * M)) (e * l ^ β / (8 * M))) :=
    ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδd]
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ1 : 2 * δ ≤ 1 := by
    have : δ ≤ 1 / 2 := by rw [hδd]; exact min_le_left _ _
    linarith
  have hδ2 : 4 * M * δ ≤ e := by
    have : δ ≤ e / (4 * M) := by
      rw [hδd]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hδ3 : 8 * M * δ ≤ e * l ^ β := by
    have : δ ≤ e * l ^ β / (8 * M) := by
      rw [hδd]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  -- the cutoff
  obtain ⟨s, hs, hμs, hvs⟩ := hsing
  obtain ⟨ν, hν⟩ : ∃ ν : Measure ℝ, ν = volume.restrict (Ioc (0 : ℝ) 1) := ⟨_, rfl⟩
  have : IsProbabilityMeasure ν := ⟨by rw [hν]; simp⟩
  have hρ0 : (μ + ν) (Ico (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.add_apply, hμ, zero_add, hν, Measure.restrict_apply measurableSet_Ico.compl]
    apply measure_mono_null _ (Real.volume_singleton (a := 1))
    intro x hx
    have h1 : ¬ (0 ≤ x ∧ x < 1) := hx.1
    have h2 : 0 < x ∧ x ≤ 1 := hx.2
    have : x = 1 := by
      by_contra hne
      exact h1 ⟨h2.1.le, lt_of_le_of_ne h2.2 hne⟩
    exact this
  obtain ⟨Ft, hFtd⟩ : ∃ Ft : ℝ → ℝ, Ft = sᶜ.indicator (fun _ : ℝ => (1 : ℝ)) := ⟨_, rfl⟩
  have hFt : MemLp Ft 2 (μ + ν) := by
    rw [hFtd]; exact (memLp_const 1).indicator hs.compl
  obtain ⟨w, hws, hwp, hw⟩ := core (μ + ν) hρ0 Ft hFt hδ
  have hwμ : eLpNorm (Ft - w) 2 μ ≤ ENNReal.ofReal δ :=
    (eLpNorm_mono_measure _ (Measure.le_add_right le_rfl)).trans hw
  have hwν : eLpNorm (Ft - w) 2 ν ≤ ENNReal.ofReal δ :=
    (eLpNorm_mono_measure _ (Measure.le_add_left le_rfl)).trans hw
  have hFtμ : ∀ᵐ x ∂μ, Ft x = 1 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμs] with x hx
    rw [hFtd]
    simp [hx]
  have hFtν : ∀ᵐ x ∂ν, Ft x = 0 := by
    rw [hν]
    apply ae_restrict_of_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hvs] with x hx
    rw [hFtd]
    simpa using hx
  have hwc : Continuous w := hws.continuous
  have hI : ∫ x in (0 : ℝ)..1, |w x| ≤ δ := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← hν]
    have hwint : Integrable w ν := by
      rw [hν]; exact hwc.integrableOn_Ioc
    have h1 : ENNReal.ofReal (∫ x, ‖w x‖ ∂ν) = ∫⁻ x, ‖w x‖ₑ ∂ν :=
      ofReal_integral_norm_eq_lintegral_enorm hwint
    have h2 : ∫⁻ x, ‖w x‖ₑ ∂ν = eLpNorm w 1 ν := eLpNorm_one_eq_lintegral_enorm.symm
    have h3 : eLpNorm w 1 ν ≤ eLpNorm w 2 ν :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hwc.aestronglyMeasurable
    have h4 : eLpNorm w 2 ν = eLpNorm (Ft - w) 2 ν := by
      apply eLpNorm_congr_norm_ae
      filter_upwards [hFtν] with x hx
      simp [hx]
    have h5 : ENNReal.ofReal (∫ x, ‖w x‖ ∂ν) ≤ ENNReal.ofReal δ := by
      rw [h1, h2]
      exact h3.trans (h4 ▸ hwν)
    exact (ENNReal.ofReal_le_ofReal_iff hδ.le).1 h5
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ → ℝ, χ = fun x => T (w x) := ⟨_, rfl⟩
  have hχs : ContDiff ℝ ∞ χ := by rw [hχ]; exact T_contDiff.comp hws
  have hχp : ∀ x, χ (x + 1) = χ x := fun x => by rw [hχ]; simp only [hwp]
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => by rw [hχ]; exact T_nonneg _
  have hχ1 : ∀ x, χ x ≤ 1 := fun x => by rw [hχ]; exact T_le_one _
  have hχw : ∀ x, χ x ≤ 2 * |w x| := fun x => by rw [hχ]; exact T_le _
  have hχw1 : ∀ x, 1 - χ x ≤ 2 * |w x - 1| := fun x => by rw [hχ]; exact one_sub_T_le _
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = fun x => D x * χ x := ⟨_, rfl⟩
  have hψs : ContDiff ℝ ∞ ψ := by rw [hψ]; exact hDs.mul hχs
  have hψc : Continuous ψ := hψs.continuous
  have hψp : ∀ x, ψ (x + 1) = ψ x := fun x => by rw [hψ]; simp only [hDp, hχp]
  have hψb : ∀ x, |ψ x| ≤ M := fun x => by
    rw [hψ]
    simp only
    rw [abs_mul, abs_of_nonneg (hχ0 x)]
    calc |D x| * χ x ≤ M * 1 := mul_le_mul (hM x) (hχ1 x) (hχ0 x) hM0.le
      _ = M := mul_one _
  have hψw : ∀ x, |ψ x| ≤ 2 * M * |w x| := fun x => by
    rw [hψ]
    simp only
    rw [abs_mul, abs_of_nonneg (hχ0 x)]
    calc |D x| * χ x ≤ M * (2 * |w x|) := mul_le_mul (hM x) (hχw x) (hχ0 x) hM0.le
      _ = 2 * M * |w x| := by ring
  have hpart : ∀ t ∈ Icc (0 : ℝ) 1, |∫ x in (0 : ℝ)..t, ψ x| ≤ 2 * M * δ := by
    intro t ht
    have hcw : Continuous fun x => 2 * M * |w x| := continuous_const.mul hwc.abs
    calc |∫ x in (0 : ℝ)..t, ψ x| ≤ ∫ x in (0 : ℝ)..t, |ψ x| :=
          intervalIntegral.norm_integral_le_integral_norm (f := ψ) (μ := volume) ht.1
      _ ≤ ∫ x in (0 : ℝ)..t, 2 * M * |w x| :=
          intervalIntegral.integral_mono_on ht.1 (hψc.abs.intervalIntegrable _ _)
            (hcw.intervalIntegrable _ _) (fun x _ => hψw x)
      _ ≤ ∫ x in (0 : ℝ)..1, 2 * M * |w x| :=
          intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
            (Eventually.of_forall fun x => by positivity) (hcw.intervalIntegrable _ _)
      _ = 2 * M * ∫ x in (0 : ℝ)..1, |w x| := intervalIntegral.integral_const_mul _ _
      _ ≤ 2 * M * δ := mul_le_mul_of_nonneg_left hI (by positivity)
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = ∫ x in (0 : ℝ)..1, ψ x := ⟨_, rfl⟩
  have hc : |c| ≤ 2 * M * δ := by rw [hcd]; exact hpart 1 ⟨zero_le_one, le_rfl⟩
  have hcont : Continuous fun t => ψ t - c := hψc.sub continuous_const
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun x => ∫ t in (0 : ℝ)..x, (ψ t - c) := ⟨_, rfl⟩
  have hhd : ∀ x, HasDerivAt h (ψ x - c) x := fun x => by
    rw [hh]
    exact (hcont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hderiv : deriv h = fun x => ψ x - c := funext fun x => (hhd x).deriv
  have hhs : ContDiff ℝ ∞ h :=
    contDiff_infty_iff_deriv.2 ⟨fun x => (hhd x).differentiableAt, by
      rw [hderiv]; exact hψs.sub contDiff_const⟩
  have hval : ∀ x, h x = (∫ t in (0 : ℝ)..x, ψ t) - c * x := fun x => by
    rw [hh]
    simp only
    rw [intervalIntegral.integral_sub (hψc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
    simp
    ring
  have hh1 : h 1 = 0 := by rw [hval, ← hcd]; ring
  have hh0 : h 0 = 0 := by rw [hval]; simp
  have hhp : ∀ x, h (x + 1) = h x := fun x => by
    have hP : Function.Periodic (fun t => ψ t - c) 1 := fun t => by simp only [hψp]
    have h1 : (∫ t in (0 : ℝ)..x, (ψ t - c)) + (∫ t in x..x + 1, (ψ t - c))
        = ∫ t in (0 : ℝ)..x + 1, (ψ t - c) :=
      intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _)
    have h2 : (∫ t in x..x + 1, (ψ t - c)) = ∫ t in (0 : ℝ)..0 + 1, (ψ t - c) :=
      hP.intervalIntegral_add_eq x 0
    have h3 : (∫ t in (0 : ℝ)..0 + 1, (ψ t - c)) = h 1 := by rw [hh]; simp
    rw [h2, h3, hh1, add_zero] at h1
    rw [hh]
    exact h1.symm
  have hhsup : ∀ x, |h x| ≤ 4 * M * δ := fun x => by
    have hP : Function.Periodic h 1 := hhp
    have e1 : h (Int.fract x) = h x := by
      have := hP.sub_int_mul_eq (x := x) ⌊x⌋
      rw [mul_one] at this
      exact this
    rw [← e1, hval]
    have ht0 := Int.fract_nonneg x
    have ht1 := (Int.fract_lt_one x).le
    have h1 := hpart (Int.fract x) ⟨ht0, ht1⟩
    have h2 : |c * Int.fract x| ≤ 2 * M * δ := by
      rw [abs_mul, abs_of_nonneg ht0]
      calc |c| * Int.fract x ≤ |c| * 1 := mul_le_mul_of_nonneg_left ht1 (abs_nonneg _)
        _ ≤ 2 * M * δ := by rw [mul_one]; exact hc
    calc |(∫ t in (0 : ℝ)..Int.fract x, ψ t) - c * Int.fract x|
        ≤ |∫ t in (0 : ℝ)..Int.fract x, ψ t| + |c * Int.fract x| := abs_sub _ _
      _ ≤ 4 * M * δ := by linarith
  have hhlip : ∀ x y, |h x - h y| ≤ 2 * M * |x - y| := fun x y => by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := h) (s := univ) (C := 2 * M)
      (x := y) (y := x) (fun z _ => (hhd z).differentiableAt) (fun z _ => by
        rw [hderiv, Real.norm_eq_abs]
        calc |ψ z - c| ≤ |ψ z| + |c| := abs_sub _ _
          _ ≤ M + 2 * M * δ := add_le_add (hψb z) hc
          _ ≤ 2 * M := by nlinarith) convex_univ (mem_univ _) (mem_univ _)
    simpa [Real.norm_eq_abs] using this
  have hhhol : ∀ x y, |h x - h y| ≤ e * |x - y| ^ β := by
    intro x y
    rcases eq_or_lt_of_le (abs_nonneg (x - y)) with hd | hd
    · have hxy : x = y := by
        have := abs_eq_zero.1 hd.symm
        linarith
      rw [hxy]
      simp only [sub_self, abs_zero]
      positivity
    · have hdβ : 0 < |x - y| ^ β := Real.rpow_pos_of_pos hd _
      rcases le_or_gt |x - y| l with hle | hgt
      · have hsplit : |x - y| = |x - y| ^ β * |x - y| ^ (1 - β) := by
          rw [← Real.rpow_add hd]
          simp
        have h2 : |x - y| ^ (1 - β) ≤ l ^ (1 - β) := Real.rpow_le_rpow hd.le hle h1β.le
        calc |h x - h y| ≤ 2 * M * |x - y| := hhlip x y
          _ = 2 * M * (|x - y| ^ β * |x - y| ^ (1 - β)) := by rw [← hsplit]
          _ ≤ 2 * M * (|x - y| ^ β * l ^ (1 - β)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul_of_nonneg_left h2 hdβ.le
          _ = (2 * M * l ^ (1 - β)) * |x - y| ^ β := by ring
          _ = e * |x - y| ^ β := by rw [hlβ]
      · have h2 : l ^ β ≤ |x - y| ^ β := Real.rpow_le_rpow hl0.le hgt.le hβ.le
        calc |h x - h y| ≤ |h x| + |h y| := abs_sub _ _
          _ ≤ 8 * M * δ := by linarith [hhsup x, hhsup y]
          _ ≤ e * l ^ β := hδ3
          _ ≤ e * |x - y| ^ β := mul_le_mul_of_nonneg_left h2 he0.le
  -- the function
  refine ⟨fun x => G x + h x, hGs.add hhs, fun x => by simp only [hGp, hhp], ?_, ?_⟩
  · have hdφ : ∀ x, deriv (fun x => G x + h x) x = deriv G x + (ψ x - c) := fun x => by
      rw [deriv_fun_add (hGd x) (hhd x).differentiableAt, (hhd x).deriv]
    have hpt : (fun x => deriv (fun x => G x + h x) x - f x)
        = ((fun x => v1 x - f x) + fun x => -(D x * (1 - χ x))) + fun _ => -c := by
      funext x
      simp only [Pi.add_apply, hdφ]
      rw [hψ, hD]
      ring
    have hm1 : AEStronglyMeasurable (fun x => v1 x - f x) μ :=
      hv1s.continuous.aestronglyMeasurable.sub hf.1
    have hm2 : AEStronglyMeasurable (fun x => -(D x * (1 - χ x))) μ :=
      (hDs.continuous.mul (continuous_const.sub hχs.continuous)).neg.aestronglyMeasurable
    have t1 : eLpNorm (fun x => v1 x - f x) 2 μ ≤ ENNReal.ofReal e := by
      have : (fun x => v1 x - f x) = v1 - f := rfl
      rw [this, eLpNorm_sub_comm]
      exact hv1
    have t2 : eLpNorm (fun x => -(D x * (1 - χ x))) 2 μ ≤ ENNReal.ofReal (2 * M * δ) := by
      have hb : ∀ᵐ x ∂μ, ‖-(D x * (1 - χ x))‖ ≤ (2 * M) * ‖(Ft - w) x‖ := by
        filter_upwards [hFtμ] with x hx
        rw [norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, Pi.sub_apply, hx,
          abs_of_nonneg (sub_nonneg.2 (hχ1 x)), abs_sub_comm 1 (w x)]
        calc |D x| * (1 - χ x) ≤ M * (2 * |w x - 1|) :=
              mul_le_mul (hM x) (hχw1 x) (sub_nonneg.2 (hχ1 x)) hM0.le
          _ = 2 * M * |w x - 1| := by ring
      calc eLpNorm (fun x => -(D x * (1 - χ x))) 2 μ
          ≤ ENNReal.ofReal (2 * M) * eLpNorm (Ft - w) 2 μ :=
            eLpNorm_le_mul_eLpNorm_of_ae_le_mul hb 2
        _ ≤ ENNReal.ofReal (2 * M) * ENNReal.ofReal δ := by gcongr
        _ = ENNReal.ofReal (2 * M * δ) := (ENNReal.ofReal_mul (by positivity)).symm
    have t3 : eLpNorm (fun _ : ℝ => -c) 2 μ ≤ ENNReal.ofReal (2 * M * δ) := by
      rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero μ)]
      simp only [measure_univ, ENNReal.one_rpow, mul_one]
      rw [Real.enorm_eq_ofReal_abs, abs_neg]
      exact ENNReal.ofReal_le_ofReal hc
    rw [hpt]
    calc eLpNorm (((fun x => v1 x - f x) + fun x => -(D x * (1 - χ x))) + fun _ => -c) 2 μ
        ≤ eLpNorm ((fun x => v1 x - f x) + fun x => -(D x * (1 - χ x))) 2 μ
          + eLpNorm (fun _ : ℝ => -c) 2 μ :=
          eLpNorm_add_le (hm1.add hm2) aestronglyMeasurable_const (by norm_num)
      _ ≤ (eLpNorm (fun x => v1 x - f x) 2 μ + eLpNorm (fun x => -(D x * (1 - χ x))) 2 μ)
          + eLpNorm (fun _ : ℝ => -c) 2 μ := by
          gcongr
          exact eLpNorm_add_le hm1 hm2 (by norm_num)
      _ ≤ (ENNReal.ofReal e + ENNReal.ofReal (2 * M * δ)) + ENNReal.ofReal (2 * M * δ) := by
          gcongr
      _ = ENNReal.ofReal (e + 2 * M * δ + 2 * M * δ) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add he0.le (by positivity)]
      _ ≤ ENNReal.ofReal ε := by
          apply ENNReal.ofReal_le_ofReal
          rw [he] at hδ2 ⊢
          linarith
  · intro x y
    have hMδ : 0 ≤ 4 * M * δ := by positivity
    constructor
    · have e1 : G x + h x - g x = (G x - g x) + h x := by ring
      rw [e1]
      calc |(G x - g x) + h x| ≤ |G x - g x| + |h x| := abs_add_le _ _
        _ ≤ e + 4 * M * δ := add_le_add (hGsup x) (hhsup x)
        _ ≤ ε := by rw [he] at hδ2 ⊢; linarith
    · have e1 : G x + h x - g x - (G y + h y - g y)
          = ((G x - g x) - (G y - g y)) + (h x - h y) := by ring
      rw [e1]
      calc |((G x - g x) - (G y - g y)) + (h x - h y)|
          ≤ |(G x - g x) - (G y - g y)| + |h x - h y| := abs_add_le _ _
        _ ≤ e * |x - y| ^ β + e * |x - y| ^ β := add_le_add (hGhol x y) (hhhol x y)
        _ = ε * |x - y| ^ β := by rw [he]; ring

end OMA.P_mo_207566

theorem OMA.solution : type_of% @OMA.S_mo_207566.main := by
  intro μ _ hμ hsing α β hβ hβα hα1 f g hf hg hhol
  obtain ⟨C, hC⟩ := hhol
  have H := fun n : ℕ => OMA.P_mo_207566.step μ hμ hsing α β hβ hβα hα1 f g hf hg C hC
    (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  choose φ h1 h2 h3 h4 using H
  refine ⟨φ, fun n => ⟨h1 n, h2 n⟩, ?_, ?_⟩
  · have hle : ∀ n, ∫⁻ x, ‖deriv (φ n) x - f x‖ₑ ^ (2 : ℝ) ∂μ
        ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) ^ (2 : ℝ) := by
      intro n
      have := MeasureTheory.eLpNorm_nnreal_pow_eq_lintegral (μ := μ)
        (f := fun x => deriv (φ n) x - f x) (p := 2) (by norm_num)
      simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at this
      rw [← this]
      exact ENNReal.rpow_le_rpow (h3 n) (by norm_num)
    have t1 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have t2 := (ENNReal.continuous_ofReal.tendsto 0).comp t1
    have t3 := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _).comp t2
    have t4 : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)) ^ (2 : ℝ))
        Filter.atTop (nhds 0) := by
      simpa [Function.comp_def] using t3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t4
      (fun n => bot_le) hle
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [Filter.eventually_ge_atTop N] with n hn x y
    have hle : 1 / ((n : ℝ) + 1) ≤ ε := by
      refine le_trans ?_ hN.le
      apply one_div_le_one_div_of_le (by positivity)
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    obtain ⟨a, b⟩ := h4 n x y
    exact ⟨a.trans hle, b.trans (mul_le_mul_of_nonneg_right hle (by positivity))⟩
