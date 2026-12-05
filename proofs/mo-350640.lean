import OMAStatements.S_mo_350640
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped RealInnerProductSpace ENNReal

section Helpers

private lemma memLp_of_map_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (hX : Measurable X)
    (hlaw : P.map X = gaussianReal 0 1) : MemLp X 2 P := by
  have hid : MemLp (id : ℝ → ℝ) 2 (P.map X) := by
    rw [hlaw]
    exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff hid.aestronglyMeasurable hX.aemeasurable).mp hid

private lemma integral_of_map_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (hX : Measurable X)
    (hlaw : P.map X = gaussianReal 0 1) : ∫ ω, X ω ∂P = 0 := by
  have h : ∫ x, x ∂(P.map X) = ∫ ω, X ω ∂P :=
    integral_map hX.aemeasurable (f := id) measurable_id.aestronglyMeasurable
  rw [← h, hlaw, integral_id_gaussianReal]

private lemma integral_sq_of_map_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (hX : Measurable X)
    (hlaw : P.map X = gaussianReal 0 1) : ∫ ω, (X ω) ^ 2 ∂P = 1 := by
  have hmap : ∫ x, x ^ 2 ∂(P.map X) = ∫ ω, (X ω) ^ 2 ∂P :=
    integral_map hX.aemeasurable (f := fun x : ℝ => x ^ 2)
      ((measurable_id.pow_const 2).aestronglyMeasurable)
  have hvar : Var[(id : ℝ → ℝ); gaussianReal 0 1] = 1 := by
    simp [variance_id_gaussianReal]
  have hmean : ∫ x, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hv2 := variance_eq_sub hmem
  simp only [id_eq, Pi.pow_apply] at hv2
  rw [hvar, hmean] at hv2
  simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hv2
  rw [← hmap, hlaw, ← hv2]

private lemma norm_sq_sum_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ψ : HilbertBasis ℕ ℝ H) (c : ℕ → ℝ) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, c k • ψ k‖ ^ 2 = ∑ k ∈ Finset.range N, (c k) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [inner_sum]
  rw [Finset.sum_eq_single k]
  · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, ψ.orthonormal.1 k]
    simp [sq]
  · intro j _ hjk
    rw [inner_smul_left, inner_smul_right, ψ.orthonormal.2 hjk.symm]
    simp
  · intro hk'
    exact absurd hk hk'

private lemma expected_norm_sq_partial_sum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : HilbertBasis ℕ ℝ H)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℕ → Ω → ℝ) (hmeas : ∀ k, Measurable (ξ k))
    (hlaw : ∀ k, P.map (ξ k) = gaussianReal 0 1) (N : ℕ) :
    ∫ ω, ‖∑ k ∈ Finset.range N, ξ k ω • ψ k‖ ^ 2 ∂P = (N : ℝ) := by
  have hpt : ∀ ω, ‖∑ k ∈ Finset.range N, ξ k ω • ψ k‖ ^ 2 =
      ∑ k ∈ Finset.range N, (ξ k ω) ^ 2 := fun ω => norm_sq_sum_orthonormal ψ (fun k => ξ k ω) N
  simp_rw [hpt]
  rw [integral_finsetSum]
  · simp_rw [fun k => integral_sq_of_map_gaussianReal P (ξ k) (hmeas k) (hlaw k)]
    simp
  · intro k _
    exact (memLp_of_map_gaussianReal P (ξ k) (hmeas k) (hlaw k)).integrable_sq

private lemma ae_diverge_in_H
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : HilbertBasis ℕ ℝ H)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → ℝ) (hindep : iIndepFun ξ P) (hmeas : ∀ k, Measurable (ξ k))
    (hlaw : ∀ k, P.map (ξ k) = gaussianReal 0 1) :
    P {ω | ∃ x : H, Tendsto (fun N => ∑ k ∈ Finset.range N, ξ k ω • ψ k) atTop (nhds x)} = 0 := by
  let E (k : ℕ) : Set Ω := ξ k ⁻¹' Icc (-1 : ℝ) 1
  have hEq (k : ℕ) : P (E k) = gaussianReal 0 1 (Icc (-1 : ℝ) 1) := by
    rw [← hlaw k, Measure.map_apply (hmeas k) measurableSet_Icc]
  have hp : gaussianReal 0 1 (Icc (-1 : ℝ) 1) < 1 := by
    have htail : 0 < gaussianReal 0 1 (Ioi (1 : ℝ)) := by
      rw [gaussianReal_apply 0 one_ne_zero, setLIntegral_pos_iff (measurable_gaussianPDF 0 1),
        Function.support_eq_univ (fun x => (gaussianPDF_pos 0 one_ne_zero x).ne'), univ_inter,
        Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    have hcompl : 0 < (gaussianReal 0 1) (Icc (-1 : ℝ) 1)ᶜ :=
      htail.trans_le (measure_mono fun x hx hx' => (not_le_of_gt hx) hx'.2)
    rw [prob_compl_eq_one_sub measurableSet_Icc] at hcompl
    simpa [tsub_pos_iff_lt] using hcompl
  have hnull (M : ℕ) : P (⋂ k : ℕ, E (M + k)) = 0 := by
    let p := gaussianReal 0 1 (Icc (-1 : ℝ) 1)
    have hfin (n : ℕ) : P (⋂ k ∈ Finset.range n, E (M + k)) = p ^ n := by
      let S : Finset ℕ := (Finset.range n).image (fun k => M + k)
      have hset : (⋂ k ∈ Finset.range n, E (M + k)) = ⋂ i ∈ S, ξ i ⁻¹' Icc (-1 : ℝ) 1 := by
        ext ω
        simp [S, E]
      rw [hset, hindep.measure_inter_preimage_eq_mul S (sets := fun _ => Icc (-1 : ℝ) 1)
        (fun _ _ => measurableSet_Icc)]
      have hcard : S.card = n := by
        rw [Finset.card_image_of_injective _ (add_right_injective M), Finset.card_range]
      calc
        ∏ i ∈ S, P (ξ i ⁻¹' Icc (-1 : ℝ) 1) = ∏ _i ∈ S, p :=
          Finset.prod_congr rfl fun i _ => hEq i
        _ = p ^ S.card := Finset.prod_const p
        _ = p ^ n := by rw [hcard]
    have hle (n : ℕ) : P (⋂ k : ℕ, E (M + k)) ≤ p ^ n := by
      rw [← hfin n]
      exact measure_mono (by intro ω hω; simp only [mem_iInter] at hω ⊢; exact fun k _ => hω k)
    have htend : Tendsto (fun n : ℕ => p ^ n) atTop (nhds 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) (bot_le)
  have hsub : {ω | ∃ x : H, Tendsto (fun N => ∑ k ∈ Finset.range N, ξ k ω • ψ k) atTop (nhds x)} ⊆
      ⋃ M : ℕ, ⋂ k : ℕ, E (M + k) := by
    intro ω ⟨x, hx⟩
    have hx1 : Tendsto (fun N => ∑ k ∈ Finset.range (N + 1), ξ k ω • ψ k) atTop (nhds x) :=
      hx.comp (tendsto_add_atTop_nat 1)
    have hdiff : Tendsto (fun k => ξ k ω • ψ k) atTop (nhds (0 : H)) := by
      have h := hx1.sub hx
      simp only [sub_self] at h
      refine h.congr fun k => ?_
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    have hnorm : Tendsto (fun k => |ξ k ω|) atTop (nhds (0 : ℝ)) := by
      have h := hdiff.norm
      simp only [norm_zero] at h
      refine h.congr fun k => ?_
      rw [norm_smul, Real.norm_eq_abs, ψ.orthonormal.1 k, mul_one]
    have hev : ∀ᶠ k in atTop, |ξ k ω| < 1 :=
      hnorm.eventually (Iio_mem_nhds one_pos)
    rw [eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    refine mem_iUnion.mpr ⟨M, mem_iInter.mpr fun k => ?_⟩
    have hk := hM (M + k) (Nat.le_add_right M k)
    exact abs_le.mp hk.le
  exact measure_mono_null hsub (measure_iUnion_null hnull)

private lemma norm_cexp_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hfac : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

private lemma tendsto_charFun_of_tendsto_L2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (S : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hSm : ∀ N, Measurable (S N)) (hYm : AEStronglyMeasurable Y P)
    (hSL2 : ∀ N, MemLp (S N) 2 P) (hYL2 : MemLp Y 2 P)
    (hconv : Tendsto (fun N => ∫ ω, (S N ω - Y ω) ^ 2 ∂P) atTop (nhds 0)) (t : ℝ) :
    Tendsto (fun N => charFun (P.map (S N)) t) atTop (nhds (charFun (P.map Y) t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * (|t| + 1))
  have hδ : 0 < δ := by positivity
  have hδ' : 0 < 2 * δ * (ε / (2 * (|t| + 1))) := by positivity
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hconv) (2 * δ * δ) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_eq_norm]
  have hS_int : Integrable (fun ω => Complex.exp (((t * S N ω : ℝ) : ℂ) * Complex.I)) P := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω => by
      rw [Complex.norm_exp_ofReal_mul_I])
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const)).comp_aestronglyMeasurable (hSm N).aestronglyMeasurable
  have hY_int : Integrable (fun ω => Complex.exp (((t * Y ω : ℝ) : ℂ) * Complex.I)) P := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω => by
      rw [Complex.norm_exp_ofReal_mul_I])
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const)).comp_aestronglyMeasurable hYm
  have hcfS : charFun (P.map (S N)) t =
      ∫ ω, Complex.exp (((t * S N ω : ℝ) : ℂ) * Complex.I) ∂P := by
    rw [charFun_apply_real, integral_map (hSm N).aemeasurable]
    · simp [Complex.ofReal_mul]
    · exact (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable
  have hcfY : charFun (P.map Y) t =
      ∫ ω, Complex.exp (((t * Y ω : ℝ) : ℂ) * Complex.I) ∂P := by
    rw [charFun_apply_real, integral_map hYm.aemeasurable]
    · simp [Complex.ofReal_mul]
    · exact (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable
  rw [hcfS, hcfY, ← integral_sub hS_int hY_int]
  have hdiff_L2 : Integrable (fun ω => (S N ω - Y ω) ^ 2) P :=
    ((hSL2 N).sub hYL2).integrable_sq
  have hdiff_abs : Integrable (fun ω => |t| * |S N ω - Y ω|) P :=
    (((hSL2 N).sub hYL2).integrable one_le_two).norm.const_mul |t|
  have hbound : ‖∫ ω, (Complex.exp (((t * S N ω : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((t * Y ω : ℝ) : ℂ) * Complex.I)) ∂P‖ ≤
      ∫ ω, |t| * (δ / 2 + (S N ω - Y ω) ^ 2 / (2 * δ)) ∂P := by
    calc
      ‖∫ ω, (Complex.exp (((t * S N ω : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((t * Y ω : ℝ) : ℂ) * Complex.I)) ∂P‖
        ≤ ∫ ω, ‖Complex.exp (((t * S N ω : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((t * Y ω : ℝ) : ℂ) * Complex.I)‖ ∂P :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, |t| * |S N ω - Y ω| ∂P := by
          refine integral_mono (hS_int.sub hY_int).norm hdiff_abs fun ω => ?_
          have h1 := norm_cexp_I_sub_le (t * S N ω) (t * Y ω)
          rwa [← mul_sub, abs_mul] at h1
      _ ≤ ∫ ω, |t| * (δ / 2 + (S N ω - Y ω) ^ 2 / (2 * δ)) ∂P := by
          refine integral_mono hdiff_abs
            ((integrable_const (δ / 2)).add (hdiff_L2.div_const (2 * δ)) |>.const_mul |t|)
            fun ω => ?_
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
          have hsq : 0 ≤ (|S N ω - Y ω| - δ) ^ 2 := sq_nonneg _
          have habs : |S N ω - Y ω| ^ 2 = (S N ω - Y ω) ^ 2 := sq_abs _
          have h2δ : (0 : ℝ) < 2 * δ := by positivity
          have hineq : 2 * δ * |S N ω - Y ω| ≤ δ ^ 2 + (S N ω - Y ω) ^ 2 := by nlinarith
          have hdiv := div_le_div_of_nonneg_right hineq h2δ.le
          have hlhs : 2 * δ * |S N ω - Y ω| / (2 * δ) = |S N ω - Y ω| := by
            field_simp
          have hrhs : (δ ^ 2 + (S N ω - Y ω) ^ 2) / (2 * δ) =
              δ / 2 + (S N ω - Y ω) ^ 2 / (2 * δ) := by
            field_simp
          linarith
  have hval : ∫ ω, |t| * (δ / 2 + (S N ω - Y ω) ^ 2 / (2 * δ)) ∂P =
      |t| * (δ / 2 + (∫ ω, (S N ω - Y ω) ^ 2 ∂P) / (2 * δ)) := by
    rw [integral_const_mul, integral_add (integrable_const _) (hdiff_L2.div_const _),
      integral_const, probReal_univ, one_smul, integral_div]
  have hsmall : ∫ ω, (S N ω - Y ω) ^ 2 ∂P < 2 * δ * δ := by
    have := hN₀ N hN
    rw [Real.dist_eq, sub_zero] at this
    exact (abs_lt.mp this).2
  have hstep : |t| * (δ / 2 + (∫ ω, (S N ω - Y ω) ^ 2 ∂P) / (2 * δ)) < ε := by
    have hdiv : (∫ ω, (S N ω - Y ω) ^ 2 ∂P) / (2 * δ) < δ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δ)]
      linarith
    have hlt : δ / 2 + (∫ ω, (S N ω - Y ω) ^ 2 ∂P) / (2 * δ) < 2 * δ := by linarith
    have ht1 : |t| < |t| + 1 := by linarith
    have hprod : |t| * (2 * δ) < (|t| + 1) * (2 * δ) :=
      mul_lt_mul_of_pos_right ht1 (by positivity)
    have heq : (|t| + 1) * (2 * δ) = ε := by
      dsimp [δ]
      field_simp
    calc
      |t| * (δ / 2 + (∫ ω, (S N ω - Y ω) ^ 2 ∂P) / (2 * δ))
        ≤ |t| * (2 * δ) := mul_le_mul_of_nonneg_left hlt.le (abs_nonneg t)
      _ < (|t| + 1) * (2 * δ) := hprod
      _ = ε := heq
  exact hbound.trans_lt (hval ▸ hstep)

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_350640.main := by
  intro H _ _ _ ψ Ω _ P _ ξ hindep hmeas hlaw
  refine ⟨expected_norm_sq_partial_sum ψ P ξ hmeas hlaw,
    ae_diverge_in_H ψ P ξ hindep hmeas hlaw, ?_⟩
  have hL2 : ∀ k, MemLp (ξ k) 2 P := fun k => memLp_of_map_gaussianReal P (ξ k) (hmeas k) (hlaw k)
  let e : ℕ → Lp ℝ 2 P := fun k => (hL2 k).toLp (ξ k)
  have he_orth : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro j k
    rw [L2.inner_def]
    have hae : (fun ω => ⟪e j ω, e k ω⟫) =ᵐ[P] fun ω => ξ j ω * ξ k ω := by
      filter_upwards [(hL2 j).coeFn_toLp, (hL2 k).coeFn_toLp] with ω hj hk
      simp [e, hj, hk, mul_comm]
    rw [integral_congr_ae hae]
    split_ifs with hjk
    · subst hjk
      simpa [sq] using integral_sq_of_map_gaussianReal P (ξ j) (hmeas j) (hlaw j)
    · have hind := hindep.indepFun hjk
      rw [hind.integral_fun_mul_eq_mul_integral (hmeas j).aestronglyMeasurable
        (hmeas k).aestronglyMeasurable,
        integral_of_map_gaussianReal P (ξ j) (hmeas j) (hlaw j),
        integral_of_map_gaussianReal P (ξ k) (hmeas k) (hlaw k), mul_zero]
  let W : H →ₗᵢ[ℝ] Lp ℝ 2 P :=
    he_orth.orthogonalFamily.linearIsometry.comp ψ.repr.toLinearIsometry
  have hW_hasSum (f : H) : HasSum (fun k => ⟪ψ k, f⟫ • e k) (W f) := by
    have h := he_orth.orthogonalFamily.hasSum_linearIsometry (ψ.repr f)
    refine h.congr_fun fun k => ?_
    simp [ψ.repr_apply_apply]
  have hW_L2 (f : H) : Tendsto
      (fun N => ∫ ω, (∑ k ∈ Finset.range N, ⟪ψ k, f⟫ * ξ k ω - W f ω) ^ 2 ∂P)
      atTop (nhds 0) := by
    have htend : Tendsto (fun N => ∑ k ∈ Finset.range N, ⟪ψ k, f⟫ • e k) atTop (nhds (W f)) :=
      (hW_hasSum f).tendsto_sum_nat
    have hnorm : Tendsto
        (fun N => ‖(∑ k ∈ Finset.range N, ⟪ψ k, f⟫ • e k) - W f‖ ^ 2) atTop (nhds 0) := by
      have hsub := (htend.sub (tendsto_const_nhds (x := W f))).norm.pow 2
      simpa using hsub
    refine hnorm.congr fun N => ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hsum_ae : (⇑(∑ k ∈ Finset.range N, ⟪ψ k, f⟫ • e k) : Ω → ℝ) =ᵐ[P]
        fun ω => ∑ k ∈ Finset.range N, ⟪ψ k, f⟫ * ξ k ω := by
      have h1 := Lp.coeFn_finsetSum (Finset.range N) (fun k => ⟪ψ k, f⟫ • e k)
      have h2 : ∀ k ∈ Finset.range N,
          (⇑(⟪ψ k, f⟫ • e k) : Ω → ℝ) =ᵐ[P] fun ω => ⟪ψ k, f⟫ * ξ k ω := by
        intro k _
        filter_upwards [Lp.coeFn_smul ⟪ψ k, f⟫ (e k), (hL2 k).coeFn_toLp] with ω hsmul hcoe
        simp [e, hsmul, hcoe]
      filter_upwards [h1, (Finset.eventually_all (Finset.range N)).mpr h2] with ω hω1 hω2
      rw [hω1, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k hk => hω2 k hk
    have hae : (fun ω => ⟪((∑ k ∈ Finset.range N, ⟪ψ k, f⟫ • e k) - W f) ω,
        ((∑ k ∈ Finset.range N, ⟪ψ k, f⟫ • e k) - W f) ω⟫) =ᵐ[P]
        fun ω => (∑ k ∈ Finset.range N, ⟪ψ k, f⟫ * ξ k ω - W f ω) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (∑ k ∈ Finset.range N, ⟪ψ k, f⟫ • e k) (W f), hsum_ae]
        with ω hsub hsum
      rw [hsub, Pi.sub_apply, hsum, RCLike.inner_apply, conj_trivial, sq]
    exact integral_congr_ae hae
  have hW_law (f : H) : P.map (W f) = gaussianReal 0 ⟨‖f‖ ^ 2, sq_nonneg _⟩ := by
    let v : NNReal := ⟨‖f‖ ^ 2, sq_nonneg _⟩
    change P.map (W f) = gaussianReal 0 v
    let S (N : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range N, ⟪ψ k, f⟫ * ξ k ω
    have hSm (N : ℕ) : Measurable (S N) :=
      Finset.measurable_sum _ fun k _ => measurable_const.mul (hmeas k)
    have hSL2 (N : ℕ) : MemLp (S N) 2 P :=
      memLp_finsetSum _ fun k _ => (hL2 k).const_mul ⟪ψ k, f⟫
    have hcf_eq (t : ℝ) : charFun (P.map (W f)) t = charFun (gaussianReal 0 v) t := by
      have h1 : Tendsto (fun N => charFun (P.map (S N)) t) atTop
          (nhds (charFun (P.map (W f)) t)) :=
        tendsto_charFun_of_tendsto_L2 P S (W f) hSm (Lp.aestronglyMeasurable (W f))
          hSL2 (Lp.memLp (W f)) (hW_L2 f) t
      have h2 : Tendsto (fun N => charFun (P.map (S N)) t) atTop
          (nhds (charFun (gaussianReal 0 v) t)) := by
        have hS_cf (N : ℕ) : charFun (P.map (S N)) t =
            Complex.exp (-(((∑ k ∈ Finset.range N, ⟪ψ k, f⟫ ^ 2) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := by
          have hind_s : iIndepFun ((Finset.range N).restrict (fun k ω => ⟪ψ k, f⟫ * ξ k ω)) P := by
            have hc : iIndepFun (fun k ω => ⟪ψ k, f⟫ * ξ k ω) P :=
              hindep.comp (fun k x => ⟪ψ k, f⟫ * x) (fun k => measurable_const.mul measurable_id)
            exact hc.precomp (g := (Subtype.val : (Finset.range N) → ℕ)) Subtype.val_injective
          have hprod := hind_s.charFun_map_fun_finsetSum_eq_prod (s := Finset.range N)
            (X := fun k ω => ⟪ψ k, f⟫ * ξ k ω)
            (fun k _ => (measurable_const.mul (hmeas k)).aemeasurable)
          have hpt := congrFun hprod t
          simp only [Finset.prod_apply] at hpt
          rw [show S N = fun ω => ∑ k ∈ Finset.range N, ⟪ψ k, f⟫ * ξ k ω from rfl, hpt]
          have hterm (k : ℕ) : charFun (P.map (fun ω => ⟪ψ k, f⟫ * ξ k ω)) t =
              Complex.exp (-((⟪ψ k, f⟫ ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := by
            rw [charFun_map_mul_comp (hmeas k).aemeasurable, hlaw k, charFun_gaussianReal]
            simp only [NNReal.coe_one]
            congr 1
            push_cast
            ring
          simp_rw [hterm]
          rw [← Complex.exp_sum]
          congr 1
          rw [← Finset.sum_div, ← Finset.sum_mul, Finset.sum_neg_distrib]
          congr 2
          push_cast
          rfl
        simp_rw [hS_cf]
        rw [charFun_gaussianReal]
        have hv : (v : ℝ) = ‖f‖ ^ 2 := rfl
        rw [hv]
        have hparseval : Tendsto (fun N => ∑ k ∈ Finset.range N, ⟪ψ k, f⟫ ^ 2) atTop
            (nhds (‖f‖ ^ 2)) := by
          have hs := ψ.hasSum_inner_mul_inner f f
          rw [real_inner_self_eq_norm_sq] at hs
          refine hs.tendsto_sum_nat.congr fun N => Finset.sum_congr rfl fun k _ => ?_
          rw [real_inner_comm f (ψ k), sq]
        have hcont : Continuous (fun r : ℝ =>
            Complex.exp (-((r : ℂ) * (t : ℂ) ^ 2 / 2))) :=
          Complex.continuous_exp.comp
            (((Complex.continuous_ofReal.mul continuous_const).div_const 2).neg)
        have hlim := (hcont.tendsto (‖f‖ ^ 2)).comp hparseval
        have hgoal : Complex.exp ((t : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - ((‖f‖ ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) =
            Complex.exp (-(((‖f‖ ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) := by
          congr 1
          push_cast
          ring
        rw [hgoal]
        refine hlim.congr' (Eventually.of_forall fun N => ?_)
        dsimp [Function.comp]
        congr 1
        ring
      exact tendsto_nhds_unique h1 h2
    have : IsProbabilityMeasure (P.map (W f)) :=
      Measure.isProbabilityMeasure_map (Lp.aestronglyMeasurable (W f)).aemeasurable
    exact Measure.ext_of_charFun (funext hcf_eq)
  have hW_mean (f : H) : ∫ ω, W f ω ∂P = 0 := by
    have h : ∫ y, y ∂(P.map (W f)) = ∫ ω, W f ω ∂P :=
      integral_map (Lp.aestronglyMeasurable (W f)).aemeasurable (f := id)
        measurable_id.aestronglyMeasurable
    rw [← h, hW_law f]
    exact integral_id_gaussianReal (μ := 0) (v := ⟨‖f‖ ^ 2, sq_nonneg _⟩)
  have hW_cov (f g : H) : ∫ ω, W f ω * W g ω ∂P = ⟪f, g⟫ := by
    have h := W.inner_map_map f g
    rw [L2.inner_def] at h
    simpa [mul_comm] using h
  exact ⟨W, hW_L2, hW_law, hW_mean, hW_cov⟩
