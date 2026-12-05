import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2
import Mathlib

/-!
# Spectral reduction of recurrence for two-point Liouville limits

H1 isolates approximate prime isotopy on a cofinal simultaneous set of dyadic
scales, as in Tao–Teräväinen, Theorem 3.6, arXiv:1708.02610. H2 isolates
Vinogradov's irrational-prime equidistribution on these intervals.
The spectral representation and all approximation steps are proved here
using squared finite Fourier polynomials, Haar orthogonality, compactness
of probability measures, and dominated convergence.
-/

-- Credit: @pRizz
-- The spectral prime-averaging strategy was outlined in desk note #1054218.

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2_H1_R1

open Filter Topology Finset MeasureTheory ArithmeticFunction
open scoped ComplexConjugate ENNReal

/-- Simultaneous approximate isotopy for two fixed positive shifts.
The full density estimate is stronger than this cofinal form. -/
def H1 : Prop :=
  let avg (m : ℕ) (f : ℕ → ℝ) :=
    let P := (Ioc (2^(m+1)) (2^(m+2))).filter Nat.Prime
    (∑ p ∈ P, f p)/(P.card:ℝ)
  ∀ (u : ℕ → ℕ) (F : ℕ → ℝ), Tendsto u atTop atTop →
    (∀ h : ℕ, 0<h → Tendsto (fun m =>
      (∑ i ∈ range (u m), (liouville (i+1)*liouville (i+1+h) : ℝ)/(i+1:ℝ)) /
        (harmonic (u m):ℝ)) atTop (𝓝 (F h))) →
    ∀ a b : ℕ, 0<a → 0<b → ∀ ε : ℝ, 0<ε → ∀ M : ℕ,
      ∃ m ≥ M, |avg m (fun p => F (a*p))-F a| ≤ ε ∧
        |avg m (fun p => F (b*p))-F b| ≤ ε

/-- Irrational prime phases vanish on dyadic intervals, by Vinogradov's
prime exponential sum estimate and the prime number theorem. -/
def H2 : Prop :=
  ∀ t : AddCircle (1:ℝ), (∀ q : ℕ, 0<q → q • t ≠ 0) → ∀ a : ℕ, 0<a →
    Tendsto (fun m : ℕ =>
      let P := (Ioc (2^(m+1)) (2^(m+2))).filter Nat.Prime
      (∑ p ∈ P, (fourier (T:=(1:ℝ)) ((a*p:ℕ):ℤ) t).re)/(P.card:ℝ))
      atTop (𝓝 0)

section Proof

set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2.H1 := by
  intro hIso hCancel
  letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let wave (h : ℤ) : C((AddCircle (1:ℝ)), ℂ) := fourier h

  let cosine (h : ℕ) : C((AddCircle (1:ℝ)), ℝ) :=
    ⟨fun t => (wave (h : ℤ) t).re, Complex.continuous_re.comp (wave _).continuous⟩

  let powerSum (w : ℕ → ℝ) (N : ℕ) (t : (AddCircle (1:ℝ))) : ℂ :=
    ∑ i ∈ range N, (w i : ℂ)*wave (i : ℤ) t

  let energy (w : ℕ → ℝ) (N : ℕ) (t : (AddCircle (1:ℝ))) : ℝ :=
    Complex.normSq (powerSum w N t)

  have energy_nonneg (w : ℕ → ℝ) (N : ℕ) (t : (AddCircle (1:ℝ))) : 0 ≤ energy w N t :=
    Complex.normSq_nonneg _

  have energy_continuous (w : ℕ → ℝ) (N : ℕ) : Continuous (energy w N) := by
    unfold energy
    apply Complex.continuous_normSq.comp
    unfold powerSum
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (wave _).continuous)

  have integral_wave (k : ℤ) :
      ∫ t : (AddCircle (1:ℝ)), wave k t ∂AddCircle.haarAddCircle = if k=0 then 1 else 0 := by
    by_cases h : k=0
    · subst k
      simp [wave]
    · rw [if_neg h]
      exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
        (fourier_add_half_inv_index h (by norm_num : (0 : ℝ) < 1))

  have expansion (w : ℕ → ℝ) (N h : ℕ) (t : (AddCircle (1:ℝ))) :
      (energy w N t : ℂ)*wave (h : ℤ) t =
        ∑ i ∈ range N, ∑ j ∈ range N,
          ((w i*w j : ℝ) : ℂ)*wave ((i : ℤ)+(h : ℤ)-(j : ℤ)) t := by
    unfold energy
    rw [← Complex.mul_conj]
    unfold powerSum
    simp only [map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum, Complex.ofReal_mul]
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    have hf : wave ((i : ℤ)+(h : ℤ)-(j : ℤ)) t =
        wave (i : ℤ) t * wave (h : ℤ) t * conj (wave (j : ℤ) t) := by
      simp only [wave, sub_eq_add_neg, fourier_add, fourier_neg]
    rw [hf]
    ring

  have integral_term (w : ℕ → ℝ) (h i j : ℕ) :
      (∫ t : (AddCircle (1:ℝ)), ((w i*w j : ℝ) : ℂ)*wave ((i : ℤ)+(h : ℤ)-(j : ℤ)) t
          ∂AddCircle.haarAddCircle)
        = if i+h=j then ((w i*w j : ℝ) : ℂ) else 0 := by
    rw [integral_const_mul, integral_wave]
    by_cases hEq : i+h=j
    · have he : (i : ℤ)+(h : ℤ)-(j : ℤ)=0 := by omega
      simp [he,hEq]
    · have he : (i : ℤ)+(h : ℤ)-(j : ℤ)≠0 := by omega
      simp [he,hEq]

  /- Orthogonality converts the spectral square to a finite autocorrelation. -/
  have integral_energy_wave (w : ℕ → ℝ) (N h : ℕ) :
      ∫ t : (AddCircle (1:ℝ)), (energy w N t : ℂ)*wave (h : ℤ) t ∂AddCircle.haarAddCircle =
        ((∑ i ∈ range (N-h), w i*w (i+h) : ℝ) : ℂ) := by
    simp_rw [expansion]
    have hterm (i j : ℕ) :
        Integrable (fun t : (AddCircle (1:ℝ)) => ((w i*w j : ℝ) : ℂ)*wave ((i : ℤ)+(h : ℤ)-(j : ℤ)) t)
          AddCircle.haarAddCircle :=
      (continuous_const.mul (wave _).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hterm i j))]
    simp_rw [integral_finsetSum _ (fun j _ => hterm _ j), integral_term]
    have hi (i : ℕ) :
        (∑ j ∈ range N, if i+h=j then ((w i*w j : ℝ) : ℂ) else 0) =
          if i+h<N then ((w i*w (i+h) : ℝ) : ℂ) else 0 := by
      simp [sum_ite_eq]
    simp_rw [hi]
    push_cast
    symm
    have hle : N-h ≤ N := Nat.sub_le _ _
    calc
      _ = (∑ i ∈ range (N-h), if i+h<N then (w i : ℂ)*(w (i+h) : ℂ) else 0) := by
        apply sum_congr rfl
        intro i hi
        have hh := mem_range.mp hi
        rw [if_pos (by omega)]
      _ = _ := by
        apply sum_subset (range_mono hle)
        intro i _ hi
        have hh : ¬ i<N-h := by simpa using hi
        rw [if_neg (by omega)]

  have integral_energy_cosine (w : ℕ → ℝ) (N h : ℕ) :
      ∫ t : (AddCircle (1:ℝ)), energy w N t*cosine h t ∂AddCircle.haarAddCircle =
        ∑ i ∈ range (N-h), w i*w (i+h) := by
    have hc : Continuous (fun t => (energy w N t : ℂ)*wave (h : ℤ) t) :=
      (Complex.continuous_ofReal.comp (energy_continuous w N)).mul (wave _).continuous
    have hi : Integrable (fun t => (energy w N t : ℂ)*wave (h : ℤ) t)
        AddCircle.haarAddCircle := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hr := integral_re hi
    change (∫ t : (AddCircle (1:ℝ)), ((energy w N t : ℂ)*wave (h : ℤ) t).re ∂AddCircle.haarAddCircle) =
        (∫ t : (AddCircle (1:ℝ)), (energy w N t : ℂ)*wave (h : ℤ) t ∂AddCircle.haarAddCircle).re at hr
    rw [integral_energy_wave w N h, Complex.ofReal_re] at hr
    simpa [cosine, Complex.mul_re] using hr

  have integral_energy (w : ℕ → ℝ) (N : ℕ) :
      ∫ t : (AddCircle (1:ℝ)), energy w N t ∂AddCircle.haarAddCircle =
        ∑ i ∈ range N, w i*w i := by
    simpa [cosine,wave,fourier_zero] using integral_energy_cosine w N 0

  let weight (g : ℕ → ℝ) (i : ℕ) : ℝ := g i / Real.sqrt (i+1 : ℝ)

  let logNumerator (g : ℕ → ℝ) (N h : ℕ) : ℝ :=
    ∑ i ∈ range N, g i * g (i+h) / (i+1 : ℝ)

  let energyNumerator (g : ℕ → ℝ) (N h : ℕ) : ℝ :=
    ∑ i ∈ range (N-h), weight g i * weight g (i+h)

  let reciprocal (i : ℕ) : ℝ := (i+1 : ℝ)⁻¹

  have harmonic_real (N : ℕ) :
      (harmonic N : ℝ) = ∑ i ∈ range N, reciprocal i := by simp [harmonic, reciprocal]

  have harmonic_top : Tendsto (fun N : ℕ => (harmonic N : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun n => log_add_one_le_harmonic n)
    exact Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

  have harmonic_pos_real {N : ℕ} (hN : 0 < N) : 0 < (harmonic N : ℝ) := by
    rw [harmonic_real]
    exact Finset.sum_pos (fun i _ => by unfold reciprocal; positivity)
      ⟨0,mem_range.mpr hN⟩

  have sqrt_product_range {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
      u ≤ Real.sqrt u*Real.sqrt v ∧ Real.sqrt u*Real.sqrt v ≤ v := by
    have h := Real.sqrt_le_sqrt huv
    have h₁ := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg u)
    have h₂ := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg v)
    rw [← pow_two, Real.sq_sqrt hu] at h₁
    rw [← pow_two, Real.sq_sqrt (hu.trans huv)] at h₂
    exact ⟨h₁,h₂⟩

  have term_error (g : ℕ → ℝ) (hg : ∀ i, |g i| ≤ 1) (i h : ℕ) :
      |weight g i * weight g (i+h) - g i*g (i+h)/(i+1 : ℝ)| ≤
        reciprocal i - reciprocal (i+h) := by
    let u : ℝ := (i:ℝ)+1
    let v : ℝ := ((i+h : ℕ) : ℝ)+1
    let d := Real.sqrt u*Real.sqrt v
    have hu : 0 < u := by dsimp [u]; positivity
    have huv : u ≤ v := by simp [u,v]
    have hD := sqrt_product_range hu.le huv
    have hd : 0 < d := hu.trans_le hD.1
    have hv : 0 < v := hu.trans_le huv
    have hlo : v⁻¹ ≤ d⁻¹ := inv_anti₀ hd hD.2
    have hhi : d⁻¹ ≤ u⁻¹ := inv_anti₀ hu hD.1
    have hg' : |g i*g (i+h)| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (hg _) (abs_nonneg _) (hg _)
    change |g i/Real.sqrt u*(g (i+h)/Real.sqrt v) - g i*g (i+h)/u| ≤ u⁻¹-v⁻¹
    rw [div_mul_div_comm, div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, abs_mul]
    change |g i*g (i+h)| * |d⁻¹-u⁻¹| ≤ u⁻¹-v⁻¹
    rw [abs_of_nonpos (sub_nonpos.mpr hhi), neg_sub]
    have h₁ := mul_le_mul_of_nonneg_right hg' (sub_nonneg.mpr hhi)
    rw [one_mul] at h₁
    linarith

  have reciprocal_sum_le (N : ℕ) : ∑ i ∈ range N, reciprocal i ≤ (N:ℝ) := by
    calc
      _ ≤ ∑ _ ∈ range N, (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        unfold reciprocal
        exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg i))
      _ = _ := by simp

  have reciprocal_gap (M h : ℕ) :
      ∑ i ∈ range M, (reciprocal i-reciprocal (i+h)) ≤ (h:ℝ) := by
    rw [sum_sub_distrib]
    have he : (∑ i ∈ range (h+M), reciprocal i) =
        (∑ i ∈ range h, reciprocal i) + ∑ i ∈ range M, reciprocal (i+h) := by
      rw [sum_range_add]
      simp [add_comm]
    have hle : (∑ i ∈ range M, reciprocal i) ≤ ∑ i ∈ range (h+M), reciprocal i := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intro i _ _
      unfold reciprocal
      positivity
    rw [he] at hle
    linarith [reciprocal_sum_le h]

  /- The geometric-mean weights and the original logarithmic weights
  differ by a bounded error at each fixed shift. -/
  have numerator_error (g : ℕ → ℝ) (hg : ∀ i, |g i| ≤ 1) (N h : ℕ) :
      |energyNumerator g N h - logNumerator g N h| ≤ 2*(h:ℝ) := by
    let M := N-h
    let A i := weight g i * weight g (i+h)
    let B i := g i*g (i+h)/(i+1 : ℝ)
    have hM : M ≤ N := Nat.sub_le _ _
    have hm : N-M ≤ h := by dsimp [M]; omega
    have hsame : |(∑ i ∈ range M, A i) - ∑ i ∈ range M, B i| ≤ (h:ℝ) := by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      exact (sum_le_sum (fun i _ => term_error g hg i h)).trans (reciprocal_gap M h)
    have htail : |∑ i ∈ range (N-M), B (M+i)| ≤ (h:ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hp (i : ℕ) : |B i| ≤ 1 := by
        unfold B
        rw [abs_div, abs_mul, abs_of_nonneg (show 0 ≤ (i:ℝ)+1 by positivity)]
        apply (div_le_iff₀ (by positivity)).2
        have hprod := mul_le_one₀ (hg i) (abs_nonneg _) (hg (i+h))
        linarith
      calc
        _ ≤ ∑ _ ∈ range (N-M), (1:ℝ) := sum_le_sum (fun i _ => hp (M+i))
        _ = (N-M : ℕ) := by simp
        _ ≤ _ := by exact_mod_cast hm
    have hs : ∑ i ∈ range N, B i =
        (∑ i ∈ range M, B i) + ∑ i ∈ range (N-M), B (M+i) := by
      conv_lhs => rw [← Nat.add_sub_of_le hM]
      rw [sum_range_add]
    change |(∑i ∈ range M, A i) - ∑i ∈ range N, B i| ≤ _
    rw [hs, ← sub_sub]
    calc
      _ ≤ |(∑i ∈ range M,A i) - ∑i ∈ range M,B i| + |∑i ∈ range (N-M),B (M+i)| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le ((∑i ∈ range M,A i) - ∑i ∈ range M,B i) (-(∑i ∈ range (N-M),B (M+i)))
      _ ≤ _ := by linarith only [hsame,htail]

  let normalizedDensity (g : ℕ → ℝ) (N : ℕ) (t : (AddCircle (1:ℝ))) : ℝ :=
    if N = 0 then 1 else energy (weight g) N t / (harmonic N : ℝ)

  have density_continuous (g : ℕ → ℝ) (N : ℕ) :
      Continuous (normalizedDensity g N) := by
    change Continuous (fun t => if N=0 then (1:ℝ) else energy (weight g) N t/(harmonic N : ℝ))
    by_cases h : N=0
    · simp only [if_pos h]
      exact continuous_const
    · simp only [if_neg h]
      exact (energy_continuous (weight g) N).div_const _

  have density_nonneg (g : ℕ → ℝ) (N : ℕ) (t : (AddCircle (1:ℝ))) : 0 ≤ normalizedDensity g N t := by
    unfold normalizedDensity
    split_ifs with h
    · norm_num
    · exact div_nonneg (energy_nonneg _ _ _) (harmonic_pos_real (Nat.pos_of_ne_zero h)).le

  have energy_mass (g : ℕ → ℝ) (hg : ∀ i, g i*g i=1) (N : ℕ) :
      ∫ t : (AddCircle (1:ℝ)), energy (weight g) N t ∂AddCircle.haarAddCircle = (harmonic N : ℝ) := by
    rw [integral_energy, harmonic_real]
    apply sum_congr rfl
    intro i _
    unfold weight reciprocal
    rw [div_mul_div_comm, hg, ← pow_two, Real.sq_sqrt (by positivity), one_div]

  have density_mass (g : ℕ → ℝ) (hg : ∀ i, g i*g i=1) (N : ℕ) :
      ∫ t : (AddCircle (1:ℝ)), normalizedDensity g N t ∂AddCircle.haarAddCircle = 1 := by
    by_cases h : N=0
    · simp [normalizedDensity,h]
    · simp only [normalizedDensity,if_neg h]
      rw [integral_div, energy_mass g hg N]
      exact div_self (harmonic_pos_real (Nat.pos_of_ne_zero h)).ne'

  let spectralMeasure (g : ℕ → ℝ) (hg : ∀ i, g i*g i=1) (N : ℕ) :
      ProbabilityMeasure (AddCircle (1:ℝ)) := by
    refine ⟨AddCircle.haarAddCircle.withDensity (fun t => ENNReal.ofReal (normalizedDensity g N t)),
      ⟨?_⟩⟩
    have hI : Integrable (normalizedDensity g N) AddCircle.haarAddCircle :=
      (density_continuous g N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (density_nonneg g N)),
      density_mass g hg N, ENNReal.ofReal_one]

  have spectralMeasure_integral (g : ℕ → ℝ) (hg : ∀ i, g i*g i=1) (N h : ℕ)
      (hN : 0 < N) :
      ∫ t : (AddCircle (1:ℝ)), cosine h t ∂(spectralMeasure g hg N : Measure (AddCircle (1:ℝ))) =
        energyNumerator g N h/(harmonic N : ℝ) := by
    change (∫ t : (AddCircle (1:ℝ)), cosine h t ∂AddCircle.haarAddCircle.withDensity
      (fun t => ENNReal.ofReal (normalizedDensity g N t))) = _
    rw [integral_withDensity_eq_integral_toReal_smul
      ((density_continuous g N).measurable.ennreal_ofReal)
      (Eventually.of_forall (fun t => ENNReal.ofReal_lt_top))]
    have he : (fun t : (AddCircle (1:ℝ)) => (ENNReal.ofReal (normalizedDensity g N t)).toReal • cosine h t) =
        fun t => (energy (weight g) N t*cosine h t)/(harmonic N : ℝ) := by
      funext t
      rw [ENNReal.toReal_ofReal (density_nonneg g N t)]
      simp only [smul_eq_mul, normalizedDensity, if_neg hN.ne']
      ring
    rw [he, integral_div, integral_energy_cosine]

  have spectral_from_limits (g : ℕ → ℝ) (hg : ∀ i, g i*g i=1) (hgb : ∀ i, |g i| ≤ 1)
      (u : ℕ → ℕ) (F : ℕ → ℝ) (hu : Tendsto u atTop atTop)
      (hF : ∀ h, 0<h → Tendsto (fun m => logNumerator g (u m) h/(harmonic (u m) : ℝ))
        atTop (𝓝 (F h))) :
      ∃ μ : ProbabilityMeasure (AddCircle (1:ℝ)), ∀ h, 0<h → F h = ∫ t : (AddCircle (1:ℝ)), cosine h t ∂(μ : Measure (AddCircle (1:ℝ))) := by
    let p (m : ℕ) := spectralMeasure g hg (u m)
    have hup : ∀ᶠ m in atTop, 0 < u m := hu.eventually (eventually_gt_atTop 0)
    obtain ⟨μ,hμ⟩ := exists_clusterPt_of_compactSpace (Filter.map p atTop)
    refine ⟨μ,?_⟩
    intro h hh
    let G (ν : ProbabilityMeasure (AddCircle (1:ℝ))) := ∫ t : (AddCircle (1:ℝ)), cosine h t ∂(ν : Measure (AddCircle (1:ℝ)))
    have Gcont : Continuous G := ProbabilityMeasure.continuous_integral_continuousMap (cosine h)
    have hnorm : ∀ᶠ m in atTop,
        ‖energyNumerator g (u m) h/(harmonic (u m) : ℝ) -
          logNumerator g (u m) h/(harmonic (u m) : ℝ)‖ ≤
          2*(h:ℝ)/(harmonic (u m) : ℝ) := by
      filter_upwards [hup] with m hm
      rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos (harmonic_pos_real hm)]
      exact div_le_div_of_nonneg_right (numerator_error g hgb (u m) h) (harmonic_pos_real hm).le
    have hsmall : Tendsto (fun m => 2*(h:ℝ)/(harmonic (u m) : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x:=2*(h:ℝ))).mul (tendsto_inv_atTop_zero.comp (harmonic_top.comp hu))
    have hd := squeeze_zero_norm' hnorm hsmall
    have hE : Tendsto (fun m => energyNumerator g (u m) h/(harmonic (u m) : ℝ)) atTop (𝓝 (F h)) := by
      simpa only [sub_add_cancel, zero_add] using hd.add (hF h hh)
    have hG : Tendsto G (Filter.map p atTop) (𝓝 (F h)) := by
      show Filter.map G (Filter.map p atTop) ≤ 𝓝 (F h)
      rw [Filter.map_map]
      exact hE.congr' (by
        filter_upwards [hup] with m hm
        exact (spectralMeasure_integral g hg (u m) h hm).symm)
    let f := 𝓝 μ ⊓ Filter.map p atTop
    have : NeBot f := hμ
    have h1 : Tendsto G f (𝓝 (G μ)) := Gcont.continuousAt.mono_left inf_le_left
    have h2 : Tendsto G f (𝓝 (F h)) := hG.mono_left inf_le_right
    exact tendsto_nhds_unique h2 h1

  let dyadicPrimes (m : ℕ) : Finset ℕ :=
    (Ioc (2^(m+1)) (2^(m+2))).filter Nat.Prime

  have dyadic_nonempty (m : ℕ) : (dyadicPrimes m).Nonempty := by
    obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(m+1)) (by positivity)
    refine ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,?_⟩,hp⟩⟩
    rw [show m+2=(m+1)+1 by omega, pow_succ, mul_comm]
    exact hhi

  let primeMean (m : ℕ) (f : ℕ → ℝ) : ℝ :=
    (∑ p ∈ dyadicPrimes m, f p)/((dyadicPrimes m).card : ℝ)

  let primePhase (m h : ℕ) (t : (AddCircle (1:ℝ))) : ℝ :=
    primeMean m (fun p => cosine (h*p) t)

  have phase_continuous (m h : ℕ) : Continuous (primePhase m h) := by
    unfold primePhase primeMean
    exact (continuous_finsetSum _ (fun p _ => (cosine _).continuous)).div_const _

  have phase_abs_le (m h : ℕ) (t : (AddCircle (1:ℝ))) : |primePhase m h t| ≤ 1 := by
    unfold primePhase primeMean
    have hN : 0 < ((dyadicPrimes m).card : ℝ) := by
      exact_mod_cast card_pos.mpr (dyadic_nonempty m)
    rw [abs_div, abs_of_pos hN]
    apply (div_le_iff₀ hN).2
    rw [one_mul]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ dyadicPrimes m, (1:ℝ) := by
        apply sum_le_sum
        intro p _
        exact (Complex.abs_re_le_norm _).trans_eq (by
          change ‖(fourier (T := (1 : ℝ)) (Int.ofNat (h*p))) t‖ = 1
          rw [fourier_apply]
          exact Circle.norm_coe _)
      _ = _ := by simp

  have phase_periodic {q : ℕ} {t : (AddCircle (1:ℝ))} (ht : q • t = 0) (m a j : ℕ) :
      primePhase m (a+j*q) t = primePhase m a t := by
    unfold primePhase primeMean
    congr 1
    apply sum_congr rfl
    intro p _
    have he : (a+j*q)*p = a*p+(j*p)*q := by ring
    change cosine ((a+j*q)*p) t = cosine (a*p) t
    rw [he]
    have hsmul : ((a*p+(j*p)*q : ℕ) : ℤ) • t = ((a*p : ℕ) : ℤ) • t := by
      have h0 : (j*p*q) • t = 0 := by
        rw [mul_comm (j*p) q, mul_nsmul, ht, nsmul_zero]
      simp only [natCast_zsmul, add_nsmul, h0, add_zero]
    simp only [cosine, ContinuousMap.coe_mk, wave, fourier_apply, hsmul]

  have mean_eq_integral_phase (μ : ProbabilityMeasure (AddCircle (1:ℝ))) (m h : ℕ) :
      primeMean m (fun p => ∫ t : (AddCircle (1:ℝ)), cosine (h*p) t ∂(μ : Measure (AddCircle (1:ℝ)))) =
        ∫ t : (AddCircle (1:ℝ)), primePhase m h t ∂(μ : Measure (AddCircle (1:ℝ))) := by
    simp only [primePhase, primeMean]
    rw [integral_div, integral_finsetSum]
    intro p _
    exact (cosine (h*p)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

  let torsion : Set (AddCircle (1:ℝ)) := {x | ∃ q : ℕ, 0<q ∧ q • x=0}
  let killed (q : ℕ) : Set (AddCircle (1:ℝ)) := {x | q • x=0}

  have killed_measurable (q : ℕ) : MeasurableSet (killed q) := by
    have h : Continuous (fun t : (AddCircle (1:ℝ)) => q • t) := by fun_prop
    exact (isClosed_eq h continuous_const).measurableSet

  have killed_dvd {q r : ℕ} (h : q ∣ r) : killed q ⊆ killed r := by
    rintro t ht
    obtain ⟨k,rfl⟩ := h
    change q • t = 0 at ht
    change (q*k) • t = 0
    rw [mul_nsmul, ht, nsmul_zero]

  have torsion_union : (⋃ j : ℕ, killed (j+1).factorial) = torsion := by
    ext t
    constructor
    · intro ht
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ht
      exact ⟨_,Nat.factorial_pos _,hj⟩
    · rintro ⟨q,hq,ht⟩
      exact Set.mem_iUnion.mpr ⟨q,killed_dvd (Nat.dvd_factorial hq (by omega)) ht⟩

  have torsion_measurable : MeasurableSet torsion := by
    rw [← torsion_union]
    exact MeasurableSet.iUnion fun _ => killed_measurable _

  have choose_denominator (μ : Measure (AddCircle (1:ℝ))) [IsFiniteMeasure μ] {δ : ℝ} (hδ : 0<δ) :
      ∃ q : ℕ, 0<q ∧ μ.real (torsion \ killed q) < δ := by
    let K (j : ℕ) := killed (j+1).factorial
    have hmono : Monotone K := fun _ _ h => killed_dvd (Nat.factorial_dvd_factorial (by omega))
    have hm := tendsto_measure_iUnion_atTop (μ:=μ) hmono
    change Tendsto (fun j => μ (killed (j+1).factorial)) atTop (𝓝 (μ (⋃ j : ℕ, killed (j+1).factorial))) at hm
    rw [torsion_union] at hm
    have hreal : Tendsto (fun j => μ.real (K j)) atTop (𝓝 (μ.real torsion)) :=
      (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hm
    have hafter : ∀ᶠ j in atTop, μ.real torsion-δ < μ.real (K j) :=
      hreal.eventually (lt_mem_nhds (by linarith))
    obtain ⟨j,hj⟩ := hafter.exists
    have hsub : K j ⊆ torsion := fun _ ht => ⟨_,Nat.factorial_pos _,ht⟩
    refine ⟨(j+1).factorial,Nat.factorial_pos _,?_⟩
    rw [measureReal_sdiff hsub (killed_measurable _)]
    linarith

  /- Once irrational phases cancel on the prime intervals, two shifts
  congruent modulo a common period have nearly equal prime averages
  against the spectral measure. -/
  have approximate_prime_means (μ : ProbabilityMeasure (AddCircle (1:ℝ)))
      (cancel : ∀ t : (AddCircle (1:ℝ)), t ∉ torsion → ∀ a : ℕ, 0<a →
        Tendsto (fun m => primePhase m a t) atTop (𝓝 0))
      {δ : ℝ} (hδ : 0<δ) :
      ∃ q : ℕ, 0<q ∧ ∀ a : ℕ, 0<a → ∀ j : ℕ,
        ∀ᶠ m in atTop,
          |primeMean m (fun p => ∫ t : (AddCircle (1:ℝ)), cosine ((a+j*q)*p) t ∂(μ:Measure (AddCircle (1:ℝ)))) -
            primeMean m (fun p => ∫ t : (AddCircle (1:ℝ)), cosine (a*p) t ∂(μ:Measure (AddCircle (1:ℝ))))| ≤ δ := by
    obtain ⟨q,hq,hsmall⟩ := choose_denominator (μ : Measure (AddCircle (1:ℝ))) (show 0<δ/4 by positivity)
    let E := (torsion \ killed q)ᶜ
    have hE : MeasurableSet E := (torsion_measurable.diff (killed_measurable _)).compl
    refine ⟨q,hq,?_⟩
    intro a ha j
    let f (m : ℕ) (t : (AddCircle (1:ℝ))) : ℝ := primePhase m (a+j*q) t - primePhase m a t
    have hcont (m : ℕ) : Continuous (f m) := (phase_continuous _ _).sub (phase_continuous _ _)
    have hinteg (m : ℕ) : Integrable (f m) (μ : Measure (AddCircle (1:ℝ))) :=
      (hcont m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hbound (m : ℕ) (t : (AddCircle (1:ℝ))) : ‖f m t‖ ≤ 2 := by
      rw [Real.norm_eq_abs]
      unfold f
      calc
        |primePhase m (a+j*q) t - primePhase m a t| ≤
            |primePhase m (a+j*q) t|+|primePhase m a t| := abs_sub _ _
        _ ≤ 2 := by linarith [phase_abs_le m (a+j*q) t,phase_abs_le m a t]
    have hpoint (t : (AddCircle (1:ℝ))) (ht : t ∈ E) : Tendsto (fun m => f m t) atTop (𝓝 0) := by
      by_cases hkill : t ∈ killed q
      · have he : ∀ m, f m t = 0 := fun m => sub_eq_zero.mpr (phase_periodic hkill m a j)
        simp only [he]
        exact tendsto_const_nhds
      · have hT : t ∉ torsion := fun htz => ht ⟨htz,hkill⟩
        simpa only [f,sub_zero] using
          (cancel t hT (a+j*q) (by omega)).sub (cancel t hT a ha)
    have hD : Tendsto (fun m => ∫ t in E, f m t ∂(μ : Measure (AddCircle (1:ℝ)))) atTop (𝓝 0) := by
      simpa only [integral_zero] using
        (tendsto_integral_filter_of_dominated_convergence
          (μ:=(μ:Measure (AddCircle (1:ℝ))).restrict E) (f:=fun _ => (0:ℝ)) (fun _ => (2:ℝ))
          (Eventually.of_forall (fun m => (hcont m).aestronglyMeasurable))
          (Eventually.of_forall (fun m => Eventually.of_forall (hbound m)))
          (integrable_const _)
          ((ae_restrict_iff' hE).2 (Eventually.of_forall hpoint)))
    have hev := hD.eventually (Metric.ball_mem_nhds (0 : ℝ) (show 0<δ/2 by positivity))
    filter_upwards [hev] with m hm
    rw [Real.dist_eq, sub_zero] at hm
    have hrest : |∫ t in Eᶜ, f m t ∂(μ : Measure (AddCircle (1:ℝ)))| ≤ 2*(μ:Measure (AddCircle (1:ℝ))).real Eᶜ := by
      rw [← Real.norm_eq_abs]
      exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun t _ => hbound m t)
    have hmass : (μ:Measure (AddCircle (1:ℝ))).real Eᶜ < δ/4 := by simpa [E] using hsmall
    rw [mean_eq_integral_phase, mean_eq_integral_phase,
      ← integral_sub ((phase_continuous _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((phase_continuous _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    change |∫ t : (AddCircle (1:ℝ)), f m t ∂(μ : Measure (AddCircle (1:ℝ)))| ≤ δ
    rw [← integral_add_compl hE (hinteg m)]
    exact (abs_add_le _ _).trans (by linarith)

  intro u F hu hF a ha ε hε
  let g (i : ℕ) : ℝ := liouville (i+1)
  have hgAbs (i : ℕ) : |g i| = 1 := by
    dsimp [g]
    rw [liouville_apply (by omega)]
    push_cast
    simp [abs_pow]
  have hg (i : ℕ) : g i*g i = 1 := by
    rw [← pow_two, ← sq_abs, hgAbs, one_pow]
  have hL (h : ℕ) (hh : 0<h) :
      Tendsto (fun m => logNumerator g (u m) h/(harmonic (u m) : ℝ)) atTop (𝓝 (F h)) := by
    have he : (fun m => logNumerator g (u m) h/(harmonic (u m) : ℝ)) =
        fun m => (∑ i ∈ range (u m), (liouville (i+1)*liouville (i+1+h) : ℝ)/(i+1:ℝ)) /
          (harmonic (u m):ℝ) := by
      funext m
      dsimp only [logNumerator]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [g, show i+h+1=i+1+h by omega]
    rw [he]
    exact hF h hh
  obtain ⟨μ,hspec⟩ := spectral_from_limits g hg (fun i => (hgAbs i).le) u F hu hL
  have hc (t : (AddCircle (1:ℝ))) (ht : t ∉ torsion) (b : ℕ) (hb : 0<b) :
      Tendsto (fun m => primePhase m b t) atTop (𝓝 0) :=
    hCancel t (fun q hq he => ht ⟨q,hq,he⟩) b hb
  obtain ⟨q,hq,hperiod⟩ := approximate_prime_means μ hc (show 0<ε/2 by positivity)
  refine ⟨q,hq,?_⟩
  intro j
  let b := a+j*q
  have hb : 0<b := by dsimp [b]; omega
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hperiod a ha j)
  obtain ⟨m,hm,heA,heB⟩ :=
    hIso u F hu hF a b ha hb (ε/4) (by positivity) M
  have eqMean (x : ℕ) (hx : 0<x) :
      primeMean m (fun p => F (x*p)) =
        primeMean m (fun p => ∫ t : (AddCircle (1:ℝ)), cosine (x*p) t ∂(μ:Measure (AddCircle (1:ℝ)))) := by
    unfold primeMean
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    exact hspec (x*p) (Nat.mul_pos hx (Finset.mem_filter.mp hp).2.pos)
  have hm' : |primeMean m (fun p => F (b*p))-primeMean m (fun p => F (a*p))| ≤ ε/2 := by
    rw [eqMean b hb, eqMean a ha]
    exact hM m hm
  let A := primeMean m (fun p => F (a*p))
  let B := primeMean m (fun p => F (b*p))
  change |A-F a| ≤ ε/4 at heA
  change |B-F b| ≤ ε/4 at heB
  change |B-A| ≤ ε/2 at hm'
  change |F b-F a| ≤ ε
  have htriangle := abs_sub_le (F b) B (F a)
  have htriangle' := abs_sub_le B A (F a)
  rw [abs_sub_comm (F b) B] at htriangle
  linarith only [htriangle,htriangle',heA,heB,hm']

end Proof
end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2_H1_R1
