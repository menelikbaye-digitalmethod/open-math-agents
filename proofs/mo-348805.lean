import OMAStatements.S_mo_348805

/-!
Disproof of MO 348805:
For any continuous map `T : [0, 1] → [0, 1]`, the spectrum of the Koopman composition operator
`Φ f = f ∘ T` on `C([0, 1], ℂ)` is either the entire closed unit disk `closedBall 0 1` or a subset
of `sphere 0 1 ∪ {0}`. Consequently, the distance between the peripheral spectrum and the rest
of the spectrum is never strictly between `0` and `1`.
-/

namespace OMA.P_mo_348805

open OMA.S_mo_348805
open scoped NNReal ENNReal Topology

lemma koopmanOp_norm_le (T : C(I, I)) : ‖koopmanOp T‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
  intro x
  exact ContinuousMap.norm_coe_le_norm f (T x)

lemma one_mem_spectrum_koopmanOp (T : C(I, I)) : (1 : ℂ) ∈ spectrum ℂ (koopmanOp T) := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  let c1 : C(I, ℂ) := 1
  have h1 : (algebraMap ℂ (C(I, ℂ) →L[ℂ] C(I, ℂ)) 1 - koopmanOp T) c1 = 0 := by
    ext x
    simp [koopmanOp, c1]
  have hu1 : (u : C(I, ℂ) →L[ℂ] C(I, ℂ)) c1 = 0 := by simpa [hu] using h1
  have hinv := congrArg (fun L : C(I, ℂ) →L[ℂ] C(I, ℂ) => L c1) u.inv_mul
  simp only [mul_apply_eq_comp, one_apply_eq_self] at hinv
  have h0 : c1 = 0 := by rw [← hinv, hu1, map_zero]
  have hval : c1 ⟨0, unitInterval.zero_mem⟩ = (0 : C(I, ℂ)) ⟨0, unitInterval.zero_mem⟩ :=
    congrArg (fun f : C(I, ℂ) => f ⟨0, unitInterval.zero_mem⟩) h0
  simp [c1] at hval

lemma norm_le_one_of_mem_spectrum (T : C(I, I)) {z : ℂ} (hz : z ∈ spectrum ℂ (koopmanOp T)) :
    ‖z‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hgt)
  have hinv_lt : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hgt
  apply hz
  rw [resolventSet, Set.mem_ofPred_eq, ContinuousLinearMap.isUnit_iff_bijective]
  let L : C(I, ℂ) →L[ℂ] C(I, ℂ) := algebraMap ℂ (C(I, ℂ) →L[ℂ] C(I, ℂ)) z - koopmanOp T
  change Function.Bijective L
  constructor
  · intro f₁ f₂ hfeq
    have hker : L (f₁ - f₂) = 0 := by rw [map_sub, hfeq, sub_self]
    suffices f₁ - f₂ = 0 from sub_eq_zero.mp this
    let d : C(I, ℂ) := f₁ - f₂
    change L d = 0 at hker
    have hzd : z • d = koopmanOp T d := by
      have hsub : (algebraMap ℂ (C(I, ℂ) →L[ℂ] C(I, ℂ)) z) d - koopmanOp T d = 0 := hker
      rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, sub_eq_zero] at hsub
      exact hsub
    have hnorm : ‖z‖ * ‖d‖ ≤ ‖d‖ := by
      calc
        ‖z‖ * ‖d‖ = ‖z • d‖ := (norm_smul z d).symm
        _ = ‖koopmanOp T d‖ := by rw [hzd]
        _ ≤ ‖koopmanOp T‖ * ‖d‖ := (koopmanOp T).le_opNorm d
        _ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right (koopmanOp_norm_le T) (norm_nonneg d)
        _ = ‖d‖ := one_mul _
    by_contra hd0
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    nlinarith
  · intro h
    let term : ℕ → C(I, ℂ) := fun k => (z⁻¹ ^ (k + 1)) • ((koopmanOp T ^ k) h)
    have hpow_le : ∀ k : ℕ, ‖(koopmanOp T ^ k) h‖ ≤ ‖h‖ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          ‖(koopmanOp T ^ (k + 1)) h‖ = ‖koopmanOp T ((koopmanOp T ^ k) h)‖ := by
            rw [pow_succ', mul_apply_eq_comp]
          _ ≤ ‖koopmanOp T‖ * ‖(koopmanOp T ^ k) h‖ := (koopmanOp T).le_opNorm _
          _ ≤ 1 * ‖h‖ := mul_le_mul (koopmanOp_norm_le T) ih (norm_nonneg _) zero_le_one
          _ = ‖h‖ := one_mul _
    have hnorm_term : ∀ k : ℕ, ‖term k‖ ≤ (‖z‖⁻¹ * ‖h‖) * ‖z⁻¹‖ ^ k := by
      intro k
      calc
        ‖term k‖ = ‖z⁻¹‖ ^ (k + 1) * ‖(koopmanOp T ^ k) h‖ := by
          rw [norm_smul, norm_pow]
        _ ≤ ‖z⁻¹‖ ^ (k + 1) * ‖h‖ := by gcongr; exact hpow_le k
        _ = (‖z‖⁻¹ * ‖h‖) * ‖z⁻¹‖ ^ k := by rw [pow_succ', norm_inv]; ring
    have hsumm : Summable term :=
      Summable.of_norm_bounded (g := fun k => (‖z‖⁻¹ * ‖h‖) * ‖z⁻¹‖ ^ k)
        ((summable_geometric_of_lt_one (norm_nonneg _) hinv_lt).mul_left _) hnorm_term
    refine ⟨∑' k : ℕ, term k, ?_⟩
    have hL_map : L (∑' k : ℕ, term k) = ∑' k : ℕ, L (term k) := L.map_tsum hsumm
    rw [hL_map]
    have hL_term : ∀ k : ℕ, L (term k) =
        (z⁻¹ ^ k) • ((koopmanOp T ^ k) h) -
          (z⁻¹ ^ (k + 1)) • ((koopmanOp T ^ (k + 1)) h) := by
      intro k
      have h1 : (algebraMap ℂ (C(I, ℂ) →L[ℂ] C(I, ℂ)) z) (term k) =
          (z⁻¹ ^ k) • ((koopmanOp T ^ k) h) := by
        rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
        dsimp [term]
        rw [smul_smul, pow_succ', ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
      have h2 : koopmanOp T (term k) = (z⁻¹ ^ (k + 1)) • ((koopmanOp T ^ (k + 1)) h) := by
        dsimp [term]
        rw [map_smul, ← mul_apply_eq_comp, ← pow_succ']
      rw [show L (term k) = (algebraMap ℂ (C(I, ℂ) →L[ℂ] C(I, ℂ)) z) (term k) - koopmanOp T (term k) from rfl,
        h1, h2]
    simp_rw [hL_term]
    have hsumm_p : Summable (fun k : ℕ => (z⁻¹ ^ k) • ((koopmanOp T ^ k) h)) := by
      refine Summable.of_norm_bounded (g := fun k => ‖h‖ * ‖z⁻¹‖ ^ k)
        ((summable_geometric_of_lt_one (norm_nonneg _) hinv_lt).mul_left _) fun k => ?_
      rw [norm_smul, norm_pow, mul_comm ‖h‖]
      gcongr
      exact hpow_le k
    have hsumm_q : Summable (fun k : ℕ => (z⁻¹ ^ (k + 1)) • ((koopmanOp T ^ (k + 1)) h)) :=
      (summable_nat_add_iff 1).mpr hsumm_p
    rw [hsumm_p.tsum_sub hsumm_q, hsumm_p.tsum_eq_zero_add]
    have h0 : (z⁻¹ ^ 0) • ((koopmanOp T ^ 0) h) = h := by
      rw [pow_zero, one_smul, pow_zero]
      rfl
    rw [h0, add_sub_cancel_right]

lemma spectralRadius_koopmanOp (T : C(I, I)) : spectralRadius ℂ (koopmanOp T) = 1 := by
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    exact ENNReal.coe_le_one_iff.mpr (norm_le_one_of_mem_spectrum T hz)
  · refine le_iSup₂_of_le (1 : ℂ) (one_mem_spectrum_koopmanOp T) ?_
    simp

lemma peripheralSpectrum_koopmanOp (T : C(I, I)) :
    peripheralSpectrum (koopmanOp T) = {z ∈ spectrum ℂ (koopmanOp T) | ‖z‖ = 1} := by
  ext z
  simp only [peripheralSpectrum, spectralRadius_koopmanOp, Set.mem_ofPred_eq, ENNReal.coe_eq_one]
  rw [← NNReal.coe_inj]
  simp

lemma koopmanOp_pow_apply (T : C(I, I)) (n : ℕ) (f : C(I, ℂ)) (x : I) :
    ((koopmanOp T ^ n) f) x = f (T^[n] x) := by
  induction n generalizing f x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih]
    exact congrArg f (Function.iterate_succ_apply' T n x).symm

lemma iterate_range_compact (T : C(I, I)) (n : ℕ) : IsCompact (Set.range (T^[n])) :=
  isCompact_range (T.continuous.iterate n)

lemma iterate_range_succ (T : C(I, I)) (n : ℕ) :
    Set.range (T^[n + 1]) = T '' Set.range (T^[n]) := by
  rw [← Set.range_comp]
  exact congrArg Set.range (funext fun x => Function.iterate_succ_apply' T n x)

lemma iterate_range_antitone (T : C(I, I)) (n : ℕ) :
    Set.range (T^[n + 1]) ⊆ Set.range (T^[n]) := by
  induction n with
  | zero =>
    intro y _
    exact ⟨y, rfl⟩
  | succ n ih =>
    conv_lhs => rw [iterate_range_succ]
    conv_rhs => rw [iterate_range_succ]
    exact Set.image_mono ih

private lemma strict_anti_bump (T : C(I, I)) (N : ℕ)
    (hne : Set.range (T^[N + 1]) ≠ Set.range (T^[N])) :
    ∃ (x₀ : I) (φ : C(I, ℂ)),
      φ (T^[N] x₀) = 1 ∧
      (∀ k < N, φ (T^[k] x₀) = 0) ∧
      (∀ y : I, φ (T^[N + 1] y) = 0) ∧
      ‖φ‖ ≤ 1 := by
  have hsub : Set.range (T^[N + 1]) ⊆ Set.range (T^[N]) := iterate_range_antitone T N
  obtain ⟨xN, hxN_mem, hxN_not⟩ := Set.exists_of_ssubset (Set.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  obtain ⟨x₀, rfl⟩ := hxN_mem
  let x : ℕ → I := fun k => T^[k] x₀
  have hx_ne : ∀ k ∈ Finset.range N, x k ≠ x N := by
    intro k hk heq
    rw [Finset.mem_range] at hk
    apply hxN_not
    have h1 : T^[N - k] (x k) = T^[N - k] (x N) := congrArg (T^[N - k]) heq
    have h2 : T^[N - k] (x k) = x N := by
      simp only [x, ← Function.iterate_add_apply]
      congr 1
      omega
    have h3 : T^[N - k] (x N) = T^[N + 1] (T^[N - k - 1] x₀) := by
      simp only [x, ← Function.iterate_add_apply]
      congr 1
      omega
    have hEq : x N = T^[N + 1] (T^[N - k - 1] x₀) := h2.symm.trans (h1.trans h3)
    change x N ∈ Set.range (T^[N + 1])
    rw [hEq]
    exact ⟨_, rfl⟩
  let F : Set I := Set.range (T^[N + 1]) ∪ ↑(Finset.image x (Finset.range N))
  have hF_closed : IsClosed F :=
    (iterate_range_compact T (N + 1)).isClosed.union (Finset.finite_toSet _).isClosed
  have hF_ne : F.Nonempty := ⟨T^[N + 1] x₀, Or.inl ⟨x₀, rfl⟩⟩
  have hxN_notF : x N ∉ F := by
    rintro (h | h)
    · exact hxN_not h
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range] at h
      obtain ⟨k, hk, hkeq⟩ := h
      exact hx_ne k (Finset.mem_range.mpr hk) hkeq
  let d : ℝ := Metric.infDist (x N) F
  have hd_pos : 0 < d := by
    rw [← hF_closed.notMem_iff_infDist_pos hF_ne]
    exact hxN_notF
  let φR : C(I, ℝ) := ⟨fun y => max 0 (1 - dist y (x N) / d), by fun_prop⟩
  let φ : C(I, ℂ) := ⟨fun y => (φR y : ℂ), Complex.continuous_ofReal.comp φR.continuous⟩
  have hφ_F : ∀ y ∈ F, φ y = 0 := by
    intro y hy
    have hle : d ≤ dist (x N) y := Metric.infDist_le_dist_of_mem hy
    rw [dist_comm] at hle
    have h1 : 1 ≤ dist y (x N) / d := (one_le_div hd_pos).mpr hle
    have hmax : max 0 (1 - dist y (x N) / d) = 0 := max_eq_left (sub_nonpos.mpr h1)
    simp [φ, φR, hmax]
  refine ⟨x₀, φ, ?_, ?_, ?_, ?_⟩
  · simp [φ, φR, x]
  · intro k hk
    exact hφ_F (x k) (Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk))))
  · intro y
    exact hφ_F (T^[N + 1] y) (Or.inl ⟨y, rfl⟩)
  · rw [ContinuousMap.norm_le _ zero_le_one]
    intro y
    have h0 : 0 ≤ φR y := le_max_left _ _
    have h1 : φR y ≤ 1 := max_le zero_le_one (sub_le_self _ (div_nonneg dist_nonneg hd_pos.le))
    simp only [φ, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_of_nonneg h0]
    exact h1

lemma closedBall_subset_of_strict_anti (T : C(I, I))
    (hanti : ∀ n : ℕ, Set.range (T^[n + 1]) ≠ Set.range (T^[n])) :
    Metric.closedBall (0 : ℂ) 1 ⊆ spectrum ℂ (koopmanOp T) := by
  have hball : Metric.ball (0 : ℂ) 1 ⊆ spectrum ℂ (koopmanOp T) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [spectrum.mem_iff]
    rintro ⟨u, hu⟩
    let R : C(I, ℂ) →L[ℂ] C(I, ℂ) := ↑u⁻¹
    have hR : ∀ f : C(I, ℂ), ‖f‖ ≤ ‖R‖ * ‖(algebraMap ℂ _ z - koopmanOp T) f‖ := by
      intro f
      have hf : f = R ((algebraMap ℂ _ z - koopmanOp T) f) := by
        have hinv := congrArg (fun L : C(I, ℂ) →L[ℂ] C(I, ℂ) => L f) u.inv_mul
        simp only [mul_apply_eq_comp, one_apply_eq_self] at hinv
        nth_rw 1 [← hinv]
        rw [hu]
      calc
        ‖f‖ = ‖R ((algebraMap ℂ _ z - koopmanOp T) f)‖ := congrArg norm hf
        _ ≤ ‖R‖ * ‖(algebraMap ℂ _ z - koopmanOp T) f‖ := R.le_opNorm _
    have hpow : Filter.Tendsto (fun n : ℕ => ‖R‖ * ‖z‖ ^ (n + 1)) Filter.atTop (nhds 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz).comp (Filter.tendsto_add_atTop_nat 1))
    obtain ⟨N, hN⟩ := (hpow.eventually (gt_mem_nhds one_pos)).exists
    obtain ⟨x₀, φ, hφ_xN, hφ_lt, hφ_succ, hφ_norm⟩ := strict_anti_bump T N (hanti N)
    let f : C(I, ℂ) := ∑ k ∈ Finset.range (N + 1), (z ^ (N - k)) • ((koopmanOp T ^ k) φ)
    have hf_x0 : f x₀ = 1 := by
      have hsum : f x₀ = ∑ k ∈ Finset.range (N + 1), z ^ (N - k) * ((koopmanOp T ^ k) φ) x₀ := by
        simp [f, ContinuousMap.coe_sum]
      simp_rw [koopmanOp_pow_apply] at hsum
      rw [hsum, Finset.sum_range_succ]
      have hzero : ∑ k ∈ Finset.range N, z ^ (N - k) * φ (T^[k] x₀) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [hφ_lt k (Finset.mem_range.mp hk), mul_zero]
      rw [hzero, zero_add, Nat.sub_self, pow_zero, one_mul, hφ_xN]
    have hf_norm : 1 ≤ ‖f‖ := by
      calc
        (1 : ℝ) = ‖f x₀‖ := by simp [hf_x0]
        _ ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f x₀
    have hpow_zero : (koopmanOp T ^ (N + 1)) φ = 0 := by
      ext y
      rw [koopmanOp_pow_apply]
      exact hφ_succ y
    have hdiff : (algebraMap ℂ (C(I, ℂ) →L[ℂ] C(I, ℂ)) z - koopmanOp T) f = (z ^ (N + 1)) • φ := by
      have hA : (algebraMap ℂ (C(I, ℂ) →L[ℂ] C(I, ℂ)) z) f =
          ∑ k ∈ Finset.range (N + 1), (z ^ (N + 1 - k)) • ((koopmanOp T ^ k) φ) := by
        simp only [f, Algebra.algebraMap_eq_smul_one, smul_apply,
          one_apply_eq_self, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hpow_eq : z * z ^ (N - k) = z ^ (N + 1 - k) := by
          rw [← pow_succ', show N - k + 1 = N + 1 - k by omega]
        rw [hpow_eq]
      have hB : (koopmanOp T) f =
          ∑ k ∈ Finset.range (N + 1), (z ^ (N - k)) • ((koopmanOp T ^ (k + 1)) φ) := by
        simp only [f, map_sum, map_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ', mul_apply_eq_comp]
      rw [sub_apply, hA, hB]
      let g : ℕ → C(I, ℂ) := fun k => (z ^ (N + 1 - k)) • ((koopmanOp T ^ k) φ)
      have htel' := Finset.sum_range_sub' g (N + 1)
      have hstep : ∀ k ∈ Finset.range (N + 1), g k - (z ^ (N - k)) • ((koopmanOp T ^ (k + 1)) φ) =
          g k - g (k + 1) := by
        intro k hk
        rw [Finset.mem_range] at hk
        dsimp [g]
        rw [show N + 1 - (k + 1) = N - k by omega]
      calc
        (∑ k ∈ Finset.range (N + 1), g k) -
            (∑ k ∈ Finset.range (N + 1), (z ^ (N - k)) • ((koopmanOp T ^ (k + 1)) φ))
          = ∑ k ∈ Finset.range (N + 1), (g k - (z ^ (N - k)) • ((koopmanOp T ^ (k + 1)) φ)) := by
            rw [← Finset.sum_sub_distrib]
        _ = ∑ k ∈ Finset.range (N + 1), (g k - g (k + 1)) := Finset.sum_congr rfl hstep
        _ = g 0 - g (N + 1) := htel'
        _ = (z ^ (N + 1)) • φ := by
          have hg0 : g 0 = (z ^ (N + 1)) • φ := by
            dsimp [g]
            rw [pow_zero]
            rfl
          have hgN : g (N + 1) = 0 := by
            dsimp [g]
            rw [hpow_zero]
            ext y
            simp
          rw [hg0, hgN, sub_zero]
    have hcontra : 1 ≤ ‖R‖ * ‖z‖ ^ (N + 1) := by
      calc
        1 ≤ ‖f‖ := hf_norm
        _ ≤ ‖R‖ * ‖(algebraMap ℂ _ z - koopmanOp T) f‖ := hR f
        _ = ‖R‖ * ‖(z ^ (N + 1)) • φ‖ := by rw [hdiff]
        _ = ‖R‖ * (‖z‖ ^ (N + 1) * ‖φ‖) := by rw [norm_smul, norm_pow]
        _ ≤ ‖R‖ * (‖z‖ ^ (N + 1) * 1) := by gcongr
        _ = ‖R‖ * ‖z‖ ^ (N + 1) := by rw [mul_one]
    linarith
  have hcl : Metric.closedBall (0 : ℂ) 1 = closure (Metric.ball (0 : ℂ) 1) :=
    (closure_ball (0 : ℂ) one_ne_zero).symm
  rw [hcl]
  exact (spectrum.isClosed (𝕜 := ℂ) (koopmanOp T)).closure_subset_iff.mpr hball

lemma exists_complex_restrict_eq {s : Set I} (hs : IsClosed s) (g : C(s, ℂ)) :
    ∃ G : C(I, ℂ), G.restrict s = g := by
  let gRe : C(s, ℝ) := ⟨fun x => (g x).re, Complex.continuous_re.comp g.continuous⟩
  let gIm : C(s, ℝ) := ⟨fun x => (g x).im, Complex.continuous_im.comp g.continuous⟩
  obtain ⟨GRe, hGRe⟩ := gRe.exists_restrict_eq hs
  obtain ⟨GIm, hGIm⟩ := gIm.exists_restrict_eq hs
  refine ⟨⟨fun x => (GRe x : ℂ) + Complex.I * (GIm x : ℂ), by fun_prop⟩, ?_⟩
  apply ContinuousMap.ext
  intro x
  apply Complex.ext
  · have hre := congrArg (fun f : C(s, ℝ) => f x) hGRe
    simpa [gRe] using hre
  · have him := congrArg (fun f : C(s, ℝ) => f x) hGIm
    simpa [gIm] using him

private lemma iterate_inv_eval (T : C(I, I)) {A : Set I} (TA S : C(A, A))
    (hTS : ∀ a : A, TA (S a) = a) (hTA_val : ∀ a : A, (TA a).1 = T a.1)
    {d : C(I, ℂ)} {z : ℂ} (hd_step : ∀ x : I, d (T x) = z * d x) :
    ∀ (k : ℕ) (a : A), d a.1 = z ^ k * d (S^[k] a).1 := by
  intro k
  induction k with
  | zero => intro a; simp
  | succ k ih =>
    intro a
    rw [ih a, Function.iterate_succ_apply']
    have hTval : T (S (S^[k] a)).1 = (S^[k] a).1 := by
      rw [← hTA_val, hTS]
    have hstep : d (S^[k] a).1 = z * d (S (S^[k] a)).1 := by
      simpa [hTval] using hd_step (S (S^[k] a)).1
    rw [hstep]
    ring

lemma not_mem_spectrum_of_stabilize_injOn (T : C(I, I)) (n : ℕ)
    (hstab : Set.range (T^[n + 1]) = Set.range (T^[n]))
    (hinj : Set.InjOn T (Set.range (T^[n]))) {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    z ∉ spectrum ℂ (koopmanOp T) := by
  rw [spectrum.mem_iff, not_not, ContinuousLinearMap.isUnit_iff_bijective]
  let A : Set I := Set.range (T^[n])
  have hA_comp : IsCompact A := iterate_range_compact T n
  have hA_closed : IsClosed A := hA_comp.isClosed
  have hTA : T '' A = A := by rw [← iterate_range_succ, hstab]
  have hT_mem : ∀ x : I, x ∈ A → T x ∈ A := fun x hx => hTA ▸ Set.mem_image_of_mem T hx
  let TA : C(A, A) := ⟨fun a => ⟨T a.1, hT_mem a.1 a.2⟩, T.continuous.subtype_map hT_mem⟩
  have hTA_bij : Function.Bijective TA := by
    refine ⟨fun a b hab => ?_, fun b => ?_⟩
    · apply Subtype.ext
      exact hinj a.2 b.2 (congrArg Subtype.val hab)
    · have hb : b.1 ∈ T '' A := hTA.symm ▸ b.2
      obtain ⟨a, ha, haeq⟩ := hb
      exact ⟨⟨a, ha⟩, Subtype.ext haeq⟩
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA_comp
  let hHomeo : A ≃ₜ A :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective TA hTA_bij) TA.continuous
  let S : C(A, A) := ⟨hHomeo.symm, hHomeo.symm.continuous⟩
  have hST : ∀ a : A, S (TA a) = a := fun a => hHomeo.left_inv a
  have hTS : ∀ a : A, TA (S a) = a := fun a => hHomeo.right_inv a
  let L : C(I, ℂ) →L[ℂ] C(I, ℂ) := algebraMap ℂ (C(I, ℂ) →L[ℂ] C(I, ℂ)) z - koopmanOp T
  constructor
  · intro f₁ f₂ hfeq
    have hker : L (f₁ - f₂) = 0 := by rw [map_sub, hfeq, sub_self]
    suffices f₁ - f₂ = 0 from sub_eq_zero.mp this
    let d : C(I, ℂ) := f₁ - f₂
    change L d = 0 at hker
    have hd_step : ∀ x : I, d (T x) = z * d x := by
      intro x
      have hx := congrArg (fun w : C(I, ℂ) => w x) hker
      simp only [L, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        koopmanOp, ContinuousMap.coe_sub, ContinuousMap.coe_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, ContinuousMap.coe_zero, Pi.zero_apply, sub_eq_zero] at hx
      exact hx.symm
    have hd_iter : ∀ m : ℕ, ∀ x : I, d (T^[m] x) = z ^ m * d x := by
      intro m x
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', hd_step, ih, pow_succ']
        ring
    have hd_A : ∀ a : A, d a.1 = 0 := by
      intro a
      have hbound : ∀ k : ℕ, ‖d a.1‖ ≤ ‖z‖ ^ k * ‖d‖ := by
        intro k
        have hSk := iterate_inv_eval T TA S hTS (fun _ => rfl) hd_step k a
        calc
          ‖d a.1‖ = ‖z‖ ^ k * ‖d (S^[k] a).1‖ := by rw [hSk, norm_mul, norm_pow]
          _ ≤ ‖z‖ ^ k * ‖d‖ := by gcongr; exact ContinuousMap.norm_coe_le_norm d _
      have htend : Filter.Tendsto (fun k : ℕ => ‖z‖ ^ k * ‖d‖) Filter.atTop (nhds 0) := by
        simpa [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz1).mul tendsto_const_nhds
      have hle0 : ‖d a.1‖ ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hbound)
      exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
    ext x
    have hxA : T^[n] x ∈ A := ⟨x, rfl⟩
    have hzero : z ^ n * d x = 0 := by rw [← hd_iter n x]; exact hd_A ⟨T^[n] x, hxA⟩
    rcases mul_eq_zero.mp hzero with hzn | hdx
    · exact absurd hzn (pow_ne_zero n hz0)
    · exact hdx
  · intro h
    let term : ℕ → C(A, ℂ) := fun k =>
      ⟨fun a => -(z ^ k * h (S^[k + 1] a).1), by fun_prop⟩
    have hnorm_term : ∀ k : ℕ, ‖term k‖ ≤ ‖h‖ * ‖z‖ ^ k := by
      intro k
      rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg h) (pow_nonneg (norm_nonneg z) k))]
      intro a
      simp only [term, ContinuousMap.coe_mk, norm_neg, norm_mul, norm_pow]
      rw [mul_comm]
      gcongr
      exact ContinuousMap.norm_coe_le_norm h _
    have hsumm : Summable term :=
      Summable.of_norm_bounded (g := fun k => ‖h‖ * ‖z‖ ^ k)
        ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left ‖h‖) hnorm_term
    let gA : C(A, ℂ) := ∑' k : ℕ, term k
    have hgA_apply : ∀ a : A, gA a = ∑' k : ℕ, -(z ^ k * h (S^[k + 1] a).1) := by
      intro a
      have hev := ContinuousLinearMap.map_tsum (ContinuousMap.evalCLM ℂ a) hsumm
      simpa [gA, term] using hev
    have hgA_eq : ∀ a : A, z * gA a - gA (TA a) = h a.1 := by
      intro a
      rw [hgA_apply a, hgA_apply (TA a)]
      have hsumm_Ta : Summable (fun k : ℕ => -(z ^ k * h (S^[k + 1] (TA a)).1)) :=
        hsumm.map (ContinuousMap.evalCLM ℂ (TA a)) (ContinuousMap.evalCLM ℂ (TA a)).continuous
      rw [hsumm_Ta.tsum_eq_zero_add, pow_zero, one_mul, zero_add, Function.iterate_one, hST a]
      have hshift : (∑' k : ℕ, -(z ^ (k + 1) * h (S^[k + 1 + 1] (TA a)).1)) =
          z * ∑' k : ℕ, -(z ^ k * h (S^[k + 1] a).1) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun k => ?_
        rw [Function.iterate_succ_apply, hST a]
        simp [pow_succ']
        ring
      rw [hshift]
      ring
    obtain ⟨g, hg⟩ := exists_complex_restrict_eq hA_closed gA
    have hg_A : ∀ a : A, g a.1 = gA a := fun a => congrArg (fun w : C(A, ℂ) => w a) hg
    let u : C(I, ℂ) := h - L g
    have hu_A : ∀ a : A, u a.1 = 0 := by
      intro a
      have ha1 : L g a.1 = z * g a.1 - g (T a.1) := by
        simp [L, koopmanOp]
      have hTa : T a.1 = (TA a).1 := rfl
      rw [ContinuousMap.sub_apply, ha1, hTa, hg_A a, hg_A (TA a), hgA_eq a, sub_self]
    have hu_pow : (koopmanOp T ^ n) u = 0 := by
      ext x
      rw [koopmanOp_pow_apply]
      exact hu_A ⟨T^[n] x, x, rfl⟩
    let v : C(I, ℂ) := ∑ k ∈ Finset.range n, (z ^ (-(k + 1 : ℤ))) • ((koopmanOp T ^ k) u)
    have hv : L v = u := by
      have hA : (algebraMap ℂ (C(I, ℂ) →L[ℂ] C(I, ℂ)) z) v =
          ∑ k ∈ Finset.range n, (z ^ (-(k : ℤ))) • ((koopmanOp T ^ k) u) := by
        simp only [v, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
          Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hzpow : z * z ^ (-(k + 1 : ℤ)) = z ^ (-(k : ℤ)) := by
          rw [← zpow_one_add₀ hz0]
          congr 1
          omega
        rw [hzpow]
      have hB : (koopmanOp T) v =
          ∑ k ∈ Finset.range n, (z ^ (-(k + 1 : ℤ))) • ((koopmanOp T ^ (k + 1)) u) := by
        simp only [v, map_sum, map_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ', mul_apply_eq_comp]
      rw [show L v = (algebraMap ℂ (C(I, ℂ) →L[ℂ] C(I, ℂ)) z) v - (koopmanOp T) v from rfl, hA, hB]
      let p : ℕ → C(I, ℂ) := fun k => (z ^ (-(k : ℤ))) • ((koopmanOp T ^ k) u)
      have htel := Finset.sum_range_sub' p n
      have hsub_eq : (∑ k ∈ Finset.range n, p k) -
          (∑ k ∈ Finset.range n, (z ^ (-(k + 1 : ℤ))) • ((koopmanOp T ^ (k + 1)) u)) =
          ∑ k ∈ Finset.range n, (p k - p (k + 1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [p]
      rw [hsub_eq, htel]
      have hp0 : p 0 = u := by
        dsimp [p]
        rw [zpow_zero, one_smul, pow_zero]
        rfl
      have hpn : p n = 0 := by
        dsimp [p]
        rw [hu_pow]
        ext x
        simp
      rw [hp0, hpn, sub_zero]
    refine ⟨g + v, ?_⟩
    rw [map_add, hv]
    dsimp [u]
    rw [add_sub_cancel]

private lemma exists_backward_orbit (T : C(I, I)) {A : Set I} (hTA : T '' A = A)
    {x₀ : I} (hx₀ : x₀ ∈ A) :
    ∃ a : ℕ → I, a 0 = x₀ ∧ (∀ k, a k ∈ A) ∧ (∀ k, T (a (k + 1)) = a k) := by
  have hpred : ∀ x : I, x ∈ A → ∃ y : I, y ∈ A ∧ T y = x := by
    intro x hx
    rw [← hTA] at hx
    exact hx
  choose pre hpreA hpreT using hpred
  let go : ℕ → {y : I // y ∈ A} := Nat.rec ⟨x₀, hx₀⟩ fun _ y => ⟨pre y.1 y.2, hpreA y.1 y.2⟩
  exact ⟨fun k => (go k).1, rfl, fun k => (go k).2, fun k => hpreT (go k).1 (go k).2⟩

private lemma dense_nonzero_power_series (c : ℕ → ℂ) (hc0 : c 0 = 1) (M : ℝ)
    (hc_bound : ∀ k, ‖c k‖ ≤ M) :
    ∀ z₀ ∈ Metric.ball (0 : ℂ) 1, ∀ ε > 0,
      ∃ z ∈ Metric.ball (0 : ℂ) 1, dist z z₀ < ε ∧
        FormalMultilinearSeries.ofScalarsSum c z ≠ 0 := by
  let g : ℂ → ℂ := FormalMultilinearSeries.ofScalarsSum c
  have hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound _ M fun k => ?_
    simpa [FormalMultilinearSeries.ofScalars_norm_eq_mul, one_pow, mul_one] using hc_bound k
  have hfp : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ c) 0 1 :=
    ⟨hrad, zero_lt_one, fun {y} hy => by
      have hy' : y ∈ Metric.eball 0 (FormalMultilinearSeries.ofScalars ℂ c).radius :=
        Metric.eball_subset_eball hrad hy
      simpa [g, FormalMultilinearSeries.ofScalarsSum, zero_add] using
        (FormalMultilinearSeries.ofScalars ℂ c).hasSum hy'⟩
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 1) := by
    refine hfp.analyticOnNhd.mono fun w hw => ?_
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff one_pos |>.mpr hw
  have hg_zero : g 0 = 1 := by simp [g, hc0]
  intro z₀ hz₀ ε hε
  by_contra hno
  push Not at hno
  have hev : g =ᶠ[𝓝 z₀] 0 := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Metric.ball z₀ ε ∩ Metric.ball 0 1,
      Filter.inter_mem (Metric.ball_mem_nhds z₀ hε) (Metric.isOpen_ball.mem_nhds hz₀),
      fun z hz => hno z hz.2 hz.1⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, g z = 0 :=
    (hev.filter_mono nhdsWithin_le_nhds).frequently
  have hball_eq : Set.EqOn g 0 (Metric.ball 0 1) :=
    hg_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_ball (0 : ℂ) 1).isPreconnected hz₀ hfreq
  have h0 := hball_eq (Metric.mem_ball_self one_pos)
  simp [hg_zero] at h0

lemma closedBall_subset_of_stabilize_not_injOn (T : C(I, I)) (n : ℕ)
    (hstab : Set.range (T^[n + 1]) = Set.range (T^[n]))
    (hninj : ¬ Set.InjOn T (Set.range (T^[n]))) :
    Metric.closedBall (0 : ℂ) 1 ⊆ spectrum ℂ (koopmanOp T) := by
  let A : Set I := Set.range (T^[n])
  have hTA : T '' A = A := by rw [← iterate_range_succ, hstab]
  simp only [Set.InjOn, not_forall] at hninj
  obtain ⟨a₀, ha₀, b₀, hb₀, hTab, hne⟩ := hninj
  obtain ⟨a, ha0, _, haT⟩ := exists_backward_orbit T hTA ha₀
  obtain ⟨b, hb0, _, hbT⟩ := exists_backward_orbit T hTA hb₀
  have hdist_pos : 0 < dist a₀ b₀ := dist_pos.mpr hne
  let φ : C(I, ℂ) := ⟨fun x => ((dist x b₀ / dist a₀ b₀ : ℝ) : ℂ), by fun_prop⟩
  have hφa0 : φ a₀ = 1 := by simp [φ, hdist_pos.ne']
  have hφb0 : φ b₀ = 0 := by simp [φ]
  let c : ℕ → ℂ := fun k => φ (a k) - φ (b k)
  have hc0 : c 0 = 1 := by simp [c, ha0, hb0, hφa0, hφb0]
  have hc_bound : ∀ k, ‖c k‖ ≤ 2 * ‖φ‖ := fun k => by
    calc
      ‖φ (a k) - φ (b k)‖ ≤ ‖φ (a k)‖ + ‖φ (b k)‖ := norm_sub_le _ _
      _ ≤ ‖φ‖ + ‖φ‖ := add_le_add (ContinuousMap.norm_coe_le_norm φ _) (ContinuousMap.norm_coe_le_norm φ _)
      _ = 2 * ‖φ‖ := by ring
  have hdense := dense_nonzero_power_series c hc0 (2 * ‖φ‖) hc_bound
  have hball_sub : Metric.ball (0 : ℂ) 1 ⊆ spectrum ℂ (koopmanOp T) := by
    intro z₀ hz₀
    rw [← (spectrum.isClosed (𝕜 := ℂ) (koopmanOp T)).closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨z, hz_ball, hz_dist, hgz⟩ := hdense z₀ hz₀ ε hε
    refine ⟨z, ?_, by rwa [dist_comm]⟩
    rw [spectrum.mem_iff]
    rintro ⟨u, hu⟩
    have hsurj : Function.Surjective (algebraMap ℂ (C(I, ℂ) →L[ℂ] C(I, ℂ)) z - koopmanOp T) :=
      (ContinuousLinearMap.isUnit_iff_bijective.mp ⟨u, hu⟩).2
    obtain ⟨f, hf⟩ := hsurj φ
    rw [Metric.mem_ball, dist_zero_right] at hz_ball
    let μ : C(I, ℂ) → ℂ := fun h => ∑' k : ℕ, z ^ k * (h (a k) - h (b k))
    have hsumm : ∀ h : C(I, ℂ), Summable (fun k : ℕ => z ^ k * (h (a k) - h (b k))) := by
      intro h
      refine Summable.of_norm_bounded (g := fun k : ℕ => (2 * ‖h‖) * ‖z‖ ^ k)
        ((summable_geometric_of_lt_one (norm_nonneg z) hz_ball).mul_left (2 * ‖h‖)) fun k => ?_
      rw [norm_mul, norm_pow, mul_comm (2 * ‖h‖)]
      gcongr
      calc
        ‖h (a k) - h (b k)‖ ≤ ‖h (a k)‖ + ‖h (b k)‖ := norm_sub_le _ _
        _ ≤ ‖h‖ + ‖h‖ := add_le_add (ContinuousMap.norm_coe_le_norm h _) (ContinuousMap.norm_coe_le_norm h _)
        _ = 2 * ‖h‖ := by ring
    have hμ_koop : μ (koopmanOp T f) = z * μ f := by
      change (∑' k : ℕ, z ^ k * (f (T (a k)) - f (T (b k)))) =
        z * ∑' k : ℕ, z ^ k * (f (a k) - f (b k))
      have hsummTf : Summable (fun k : ℕ => z ^ k * (f (T (a k)) - f (T (b k)))) :=
        hsumm (koopmanOp T f)
      rw [hsummTf.tsum_eq_zero_add]
      have h0 : z ^ 0 * (f (T (a 0)) - f (T (b 0))) = 0 := by
        rw [ha0, hb0, hTab, sub_self, mul_zero]
      rw [h0, zero_add, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [haT k, hbT k, pow_succ']
      ring
    have hμ_sub : μ ((algebraMap ℂ _ z - koopmanOp T) f) = 0 := by
      have h1 : (algebraMap ℂ (C(I, ℂ) →L[ℂ] C(I, ℂ)) z - koopmanOp T) f =
          z • f - koopmanOp T f := by
        simp [Algebra.algebraMap_eq_smul_one]
      rw [h1]
      have hEq : (fun k : ℕ => z ^ k * ((z • f - koopmanOp T f) (a k) - (z • f - koopmanOp T f) (b k))) =
          (fun k : ℕ => z ^ k * ((z • f) (a k) - (z • f) (b k)) -
            z ^ k * ((koopmanOp T f) (a k) - (koopmanOp T f) (b k))) := by
        ext k
        simp only [ContinuousMap.coe_sub, Pi.sub_apply]
        ring
      have hlin : μ (z • f - koopmanOp T f) = z * μ f - μ (koopmanOp T f) := by
        change ∑' k : ℕ, z ^ k * ((z • f - koopmanOp T f) (a k) - (z • f - koopmanOp T f) (b k)) =
          z * (∑' k : ℕ, z ^ k * (f (a k) - f (b k))) -
            ∑' k : ℕ, z ^ k * ((koopmanOp T f) (a k) - (koopmanOp T f) (b k))
        rw [hEq, (hsumm (z • f)).tsum_sub (hsumm (koopmanOp T f)), ← tsum_mul_left]
        congr 1
        refine tsum_congr fun k => ?_
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hlin, hμ_koop, sub_self]
    have hg_eq : FormalMultilinearSeries.ofScalarsSum c z = μ φ := by
      simp only [FormalMultilinearSeries.ofScalarsSum_eq_tsum, smul_eq_mul, μ]
      refine tsum_congr fun k => ?_
      rw [mul_comm]
    rw [hf, ← hg_eq] at hμ_sub
    exact hgz hμ_sub
  have hcl : Metric.closedBall (0 : ℂ) 1 = closure (Metric.ball (0 : ℂ) 1) :=
    (closure_ball (0 : ℂ) one_ne_zero).symm
  rw [hcl]
  exact (spectrum.isClosed (𝕜 := ℂ) (koopmanOp T)).closure_subset_iff.mpr hball_sub

lemma spectrum_dichotomy (T : C(I, I)) :
    Metric.closedBall (0 : ℂ) 1 ⊆ spectrum ℂ (koopmanOp T) ∨
      spectrum ℂ (koopmanOp T) ⊆ Metric.sphere (0 : ℂ) 1 ∪ {0} := by
  by_cases hanti : ∀ n : ℕ, Set.range (T^[n + 1]) ≠ Set.range (T^[n])
  · exact Or.inl (closedBall_subset_of_strict_anti T hanti)
  · push Not at hanti
    obtain ⟨n, hstab⟩ := hanti
    by_cases hinj : Set.InjOn T (Set.range (T^[n]))
    · right
      intro z hz
      by_cases hz0 : z = 0
      · exact Or.inr hz0
      · left
        rw [Metric.mem_sphere, dist_zero_right]
        have hle : ‖z‖ ≤ 1 := norm_le_one_of_mem_spectrum T hz
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact absurd hz (not_mem_spectrum_of_stabilize_injOn T n hstab hinj hz0 hlt)
        · exact heq
    · exact Or.inl (closedBall_subset_of_stabilize_not_injOn T n hstab hinj)

lemma setDist_nonpos_of_closedBall_subset (T : C(I, I))
    (hsub : Metric.closedBall (0 : ℂ) 1 ⊆ spectrum ℂ (koopmanOp T)) :
    setDist (peripheralSpectrum (koopmanOp T))
      (spectrum ℂ (koopmanOp T) \ peripheralSpectrum (koopmanOp T)) ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h1_periph : (1 : ℂ) ∈ peripheralSpectrum (koopmanOp T) := by
    rw [peripheralSpectrum_koopmanOp]
    exact ⟨one_mem_spectrum_koopmanOp T, by simp⟩
  let w : ℂ := ((1 - δ : ℝ) : ℂ)
  have hw_spec : w ∈ spectrum ℂ (koopmanOp T) := by
    apply hsub
    rw [Metric.mem_closedBall, dist_zero_right]
    simp only [w, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hδ_lt_one.le)]
    linarith
  have hw_not_periph : w ∉ peripheralSpectrum (koopmanOp T) := by
    rw [peripheralSpectrum_koopmanOp]
    rintro ⟨_, hnorm⟩
    simp only [w, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hδ_lt_one.le)] at hnorm
    linarith
  have hmem : dist (1 : ℂ) w ∈
      {d : ℝ | ∃ a ∈ peripheralSpectrum (koopmanOp T),
        ∃ b ∈ spectrum ℂ (koopmanOp T) \ peripheralSpectrum (koopmanOp T), d = dist a b} :=
    ⟨1, h1_periph, w, ⟨hw_spec, hw_not_periph⟩, rfl⟩
  have hbdd : BddBelow {d : ℝ | ∃ a ∈ peripheralSpectrum (koopmanOp T),
      ∃ b ∈ spectrum ℂ (koopmanOp T) \ peripheralSpectrum (koopmanOp T), d = dist a b} :=
    ⟨0, fun d ⟨_, _, _, _, hd⟩ => hd ▸ dist_nonneg⟩
  have hinf_le : setDist (peripheralSpectrum (koopmanOp T))
      (spectrum ℂ (koopmanOp T) \ peripheralSpectrum (koopmanOp T)) ≤ dist (1 : ℂ) w :=
    csInf_le hbdd hmem
  have hdist_eq : dist (1 : ℂ) w = δ := by
    rw [Complex.dist_eq]
    have hsub_eq : (1 : ℂ) - w = (δ : ℂ) := by simp [w]
    rw [hsub_eq, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
  linarith

lemma not_between_of_subset_sphere_union_zero (T : C(I, I))
    (hsub : spectrum ℂ (koopmanOp T) ⊆ Metric.sphere (0 : ℂ) 1 ∪ {0}) :
    ¬ (0 < setDist (peripheralSpectrum (koopmanOp T))
            (spectrum ℂ (koopmanOp T) \ peripheralSpectrum (koopmanOp T)) ∧
       setDist (peripheralSpectrum (koopmanOp T))
            (spectrum ℂ (koopmanOp T) \ peripheralSpectrum (koopmanOp T)) < 1) := by
  rintro ⟨hpos, hlt⟩
  let S := {d : ℝ | ∃ a ∈ peripheralSpectrum (koopmanOp T),
    ∃ b ∈ spectrum ℂ (koopmanOp T) \ peripheralSpectrum (koopmanOp T), d = dist a b}
  by_cases hS : S = ∅
  · have h0 : setDist (peripheralSpectrum (koopmanOp T))
        (spectrum ℂ (koopmanOp T) \ peripheralSpectrum (koopmanOp T)) = 0 := by
      change sInf S = 0
      rw [hS, Real.sInf_empty]
    linarith
  · have hne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hS
    have hall : ∀ d ∈ S, d = 1 := by
      rintro d ⟨a, ha, b, hb, rfl⟩
      rw [peripheralSpectrum_koopmanOp] at ha hb
      have hb_mem : b ∈ Metric.sphere (0 : ℂ) 1 ∪ {0} := hsub hb.1
      have hb_zero : b = 0 := by
        rcases hb_mem with hsph | hz
        · exfalso
          apply hb.2
          exact ⟨hb.1, by simpa [Metric.mem_sphere, dist_zero_right] using hsph⟩
        · exact hz
      rw [hb_zero, dist_zero_right]
      exact ha.2
    obtain ⟨d₀, hd₀⟩ := hne
    have hS_eq : S = {1} := by
      ext d
      exact ⟨fun hd => hall d hd, fun hd => hd ▸ hall d₀ hd₀ ▸ hd₀⟩
    have h1 : setDist (peripheralSpectrum (koopmanOp T))
        (spectrum ℂ (koopmanOp T) \ peripheralSpectrum (koopmanOp T)) = 1 := by
      change sInf S = 1
      rw [hS_eq, csInf_singleton]
    linarith

end OMA.P_mo_348805

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348805.main) := by
  rintro ⟨T, _, _, hpos, hlt⟩
  rcases OMA.P_mo_348805.spectrum_dichotomy T with hball | hsph
  · have hle := OMA.P_mo_348805.setDist_nonpos_of_closedBall_subset T hball
    linarith
  · exact OMA.P_mo_348805.not_between_of_subset_sphere_union_zero T hsph ⟨hpos, hlt⟩
