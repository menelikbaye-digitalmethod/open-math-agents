import OMAStatements.S_arxiv_2611_27863

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace OMA.R_arxiv_2611_27863_R1

/-!
# Reduction R1 for `arxiv-2611.27863` (Sabot, Conjectures 1 and 2)

We establish four unconditional mathematical pillars for `arxiv-2611.27863` in Lean 4:

1. **Complete Unconditional Calibration of `r_*(p) ∈ (0, 1)` (`onePointTarget_pos`,
   `onePointTarget_le_mul_one_sub_two_div_pi`, `strictMonoOn_onePointIntegral`,
   `continuousOn_onePointIntegral`, `onePointTarget_lt_onePointIntegral_one`,
   `exists_unique_calibration`, `calibration_lt_one`):**
   Using log-convexity of `Real.Gamma`, concavity of fractional powers, rescaled Lebesgue
   integration, and dominated convergence, we prove unconditionally that for every `0 < p ≤ 1 / 2`
   there exists a unique `r > 0` solving `onePointIntegral p r = onePointTarget p`, and that this
   calibrated parameter satisfies `0 < r < 1`. This discharges the outer existential quantifier
   completely.

2. **Spectral Invertibility, Symmetry, and Sabot's Ward Identity (`energyMatrix_isSymm`,
   `energyMatrix_isHermitian`, `isUnit_shifted_resolvent`, `ward_identity_im`,
   `conductance_isSymm`, `conductance_diag_pos`, `pinning_pos`):**
   Every shifted Schrödinger operator `H + diag(v) + i δ I` (`δ > 0`) is strictly invertible and
   complex-symmetric, and satisfies the exact Ward identity
   `-(A⁻¹ o o).im = δ * ∑ j, ‖A⁻¹ o j‖ ^ 2 > 0`, ensuring `conductance` symmetry and strict
   positivity of diagonal conductances and uniform pinning.

3. **Graph-Automorphism Equivariance and Origin Elimination (`lapMatrix_submatrix_iso`,
   `energyMatrix_submatrix_iso`, `conductance_apply_iso`, `pinning_apply_iso`, `pinning_const`,
   `andersonMoment_eq_of_iso`, `sigmaMoment_eq_of_iso`):**
   Under any graph automorphism `e : G ≃g G`, `conductance` is invariant (`W (e i) (e j) = W i j`),
   `pinning` is constant across all vertices of a vertex-transitive graph, and both
   `andersonMoment` and `sigmaMoment` are invariant under `o ↦ e o` via product-measure and
   positive-definite-cone permutation invariance. This closes `n = 0` vacuously and eliminates the
   site quantifier `∀ o : Fin n` in favor of `0`.

4. **Exact Scalar Reduction of the `n = 1` Base Case (`andersonMoment_fin_one_eq`,
   `sigmaMoment_fin_one_eq`):**
   For `n = 1` (`K_1`), we unconditionally collapse `SimpleGraph (Fin 1)`, `1 × 1` complex
   resolvents, `Measure.pi`, `Matrix.PosDef`, and `Matrix.det` to explicit 1D scalar Cauchy and
   Inverse-Gaussian integrals (`H1`, corresponding to Proposition 5.1 of `arXiv:2611.27863`),
   isolating the genuinely open multi-site comparisons (`n ≥ 2`) at vertex `0` in `H2` and `H3`.
-/

def H1 : Prop :=
  ∀ (p r a ε : ℝ), 0 < p → p ≤ 1 / 2 → 0 < r → r < 1 →
    OMA.S_arxiv_2611_27863.onePointIntegral p r = OMA.S_arxiv_2611_27863.onePointTarget p →
    0 < ε →
    let w : ℝ := (a ^ 2 + (1 + ε) ^ 2 / 2)⁻¹
    let μ := ProbabilityTheory.cauchyMeasure 0 (Real.toNNReal (1 / Real.sqrt 2))
    let dens : ℝ → ℝ → ℝ := fun q x =>
      Real.exp (-x / 2 - (q * ε * w) ^ 2 / (2 * x) + q * ε * w) / Real.sqrt x
    (∫ x in Set.Ioi (0 : ℝ), (ε * w + w * (r * ε * w / x)) ^ p * dens r x) /
        (∫ x in Set.Ioi (0 : ℝ), dens r x) ≤
      (∫ v : ℝ, (ε / ((a + v) ^ 2 + ε ^ 2 / 2)) ^ p ∂μ) ∧
    (∫ v : ℝ, (ε / ((a + v) ^ 2 + ε ^ 2 / 2)) ^ p ∂μ) ≤
      (∫ x in Set.Ioi (0 : ℝ), (ε * w + w * (ε * w / x)) ^ p * dens 1 x) /
        (∫ x in Set.Ioi (0 : ℝ), dens 1 x)

def H2 : Prop :=
  ∀ (p r : ℝ), 0 < p → p ≤ 1 / 2 → 0 < r → r < 1 →
    OMA.S_arxiv_2611_27863.onePointIntegral p r = OMA.S_arxiv_2611_27863.onePointTarget p →
    ∀ (m : ℕ) (G : SimpleGraph (Fin (m + 2))),
      G.Connected →
      (∀ i j : Fin (m + 2), ∃ e : G ≃g G, e i = j) →
      ∀ (E disorder ε : ℝ), 0 < disorder → 0 < ε →
        let H := OMA.S_arxiv_2611_27863.energyMatrix G E disorder
        let W := OMA.S_arxiv_2611_27863.conductance H ε
        let η := OMA.S_arxiv_2611_27863.pinning W ε
        OMA.S_arxiv_2611_27863.sigmaMoment W η r p 0 ≤
          OMA.S_arxiv_2611_27863.andersonMoment H ε p 0

def H3 : Prop :=
  ∀ (p : ℝ), 0 < p → p ≤ 1 / 2 →
    ∀ (m : ℕ) (G : SimpleGraph (Fin (m + 2))),
      G.Connected →
      (∀ i j : Fin (m + 2), ∃ e : G ≃g G, e i = j) →
      ∀ (E disorder ε : ℝ), 0 < disorder → 0 < ε →
        let H := OMA.S_arxiv_2611_27863.energyMatrix G E disorder
        let W := OMA.S_arxiv_2611_27863.conductance H ε
        let η := OMA.S_arxiv_2611_27863.pinning W ε
        OMA.S_arxiv_2611_27863.andersonMoment H ε p 0 ≤
          OMA.S_arxiv_2611_27863.sigmaMoment W η 1 p 0

lemma conductance_apply {n : ℕ} (H : OMA.S_arxiv_2611_27863.ComplexMatrix n) (ε : ℝ)
    (i j : Fin n) :
    OMA.S_arxiv_2611_27863.conductance H ε i j =
      ‖(H + (((1 + ε) / Real.sqrt 2 : ℝ) : ℂ) • Complex.I •
        (1 : OMA.S_arxiv_2611_27863.ComplexMatrix n))⁻¹ i j‖ ^ 2 :=
  rfl

lemma conductance_nonneg {n : ℕ} (H : OMA.S_arxiv_2611_27863.ComplexMatrix n) (ε : ℝ)
    (i j : Fin n) :
    0 ≤ OMA.S_arxiv_2611_27863.conductance H ε i j := by
  rw [conductance_apply]
  exact sq_nonneg _

lemma pinning_apply {n : ℕ} (W : OMA.S_arxiv_2611_27863.RealMatrix n) (ε : ℝ) (i : Fin n) :
    OMA.S_arxiv_2611_27863.pinning W ε i = ε * ∑ j : Fin n, W i j :=
  rfl

/-! ### Pillar 1: Unconditional Calibration of `r_*(p) ∈ (0, 1)` -/

lemma log_Gamma_add_one {x : ℝ} (hx : 0 < x) :
    Real.log (Real.Gamma (x + 1)) = Real.log (Real.Gamma x) + Real.log x := by
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne', add_comm]

lemma log_Gamma_three_halves :
    Real.log (Real.Gamma (3 / 2 : ℝ)) = Real.log (Real.sqrt Real.pi) - Real.log 2 := by
  have h1 : (3 / 2 : ℝ) = 1 / 2 + 1 := by ring
  rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [show (1 / 2 : ℝ) * Real.sqrt Real.pi = Real.sqrt Real.pi / 2 by ring,
    Real.log_div hpi.ne' (by norm_num)]

lemma slope_mono_log_Gamma {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    (Real.log (Real.Gamma y) - Real.log (Real.Gamma x)) / (y - x) ≤
      (Real.log (Real.Gamma z) - Real.log (Real.Gamma y)) / (z - y) := by
  have hz : 0 < z := hx.trans (hxy.trans hyz)
  exact (convexOn_iff_slope_mono_adjacent.mp Real.convexOn_log_Gamma).2 hx hz hxy hyz

lemma log_Gamma_half_step_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log (Real.Gamma (x + 1 / 2)) - Real.log (Real.Gamma x) ≤
      Real.log (Real.Gamma (y + 1 / 2)) - Real.log (Real.Gamma y) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · by_cases hmid : x + 1 / 2 ≤ y
    · rcases eq_or_lt_of_le hmid with heq | hlt2
      · rw [← heq]
        have hs := slope_mono_log_Gamma hx (by linarith : x < x + 1 / 2)
          (by linarith : x + 1 / 2 < x + 1 / 2 + 1 / 2)
        have hd1 : x + 1 / 2 - x = 1 / 2 := by ring
        have hd2 : x + 1 / 2 + 1 / 2 - (x + 1 / 2) = 1 / 2 := by ring
        rw [hd1, hd2, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 1 / 2)] at hs
        exact hs
      · have hs1 := slope_mono_log_Gamma hx (by linarith : x < x + 1 / 2) hlt2
        have hs2 := slope_mono_log_Gamma (by linarith : 0 < x + 1 / 2) hlt2
          (by linarith : y < y + 1 / 2)
        have hs := hs1.trans hs2
        have hd1 : x + 1 / 2 - x = 1 / 2 := by ring
        have hd2 : y + 1 / 2 - y = 1 / 2 := by ring
        rw [hd1, hd2, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 1 / 2)] at hs
        exact hs
    · have hmid' : y < x + 1 / 2 := not_le.mp hmid
      have hs1 := slope_mono_log_Gamma hx hlt hmid'
      have hs2 := slope_mono_log_Gamma (hx.trans hlt) hmid' (by linarith : x + 1 / 2 < y + 1 / 2)
      have hs := hs1.trans hs2
      have hd1 : y - x > 0 := sub_pos.mpr hlt
      have hd2 : y + 1 / 2 - (x + 1 / 2) = y - x := by ring
      rw [hd2, div_le_div_iff_of_pos_right hd1] at hs
      linarith

theorem onePointTarget_pos {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) :
    0 < OMA.S_arxiv_2611_27863.onePointTarget p := by
  unfold OMA.S_arxiv_2611_27863.onePointTarget
  have hGp : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp₀
  have hGph : 0 < Real.Gamma (p + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hsqpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [sub_pos, div_lt_iff₀ (mul_pos hsqpi hGp),
    show p * (Real.sqrt Real.pi * Real.Gamma p) = Real.sqrt Real.pi * (p * Real.Gamma p) by ring,
    ← Real.Gamma_add_one hp₀.ne']
  have hGp1 : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith)
  suffices hlog :
      Real.log (Real.Gamma 1) - Real.log (Real.Gamma (1 / 2)) <
        Real.log (Real.Gamma (p + 1)) - Real.log (Real.Gamma (p + 1 / 2)) by
    rw [Real.Gamma_one, Real.log_one, zero_sub, Real.Gamma_one_half_eq] at hlog
    have hmul : Real.log (Real.Gamma (p + 1 / 2)) <
        Real.log (Real.sqrt Real.pi * Real.Gamma (p + 1)) := by
      rw [Real.log_mul hsqpi.ne' hGp1.ne']
      linarith
    exact (Real.log_lt_log_iff hGph (mul_pos hsqpi hGp1)).mp hmul
  rcases eq_or_lt_of_le hp₁ with rfl | hplt
  · have h32 : (1 / 2 : ℝ) + 1 = 3 / 2 := by ring
    have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by ring
    rw [h32, h1, Real.Gamma_one, Real.log_one, Real.Gamma_one_half_eq, log_Gamma_three_halves]
    have hpi2 : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    have hmul : (2 : ℝ) < Real.sqrt Real.pi * Real.sqrt Real.pi := by
      rw [Real.mul_self_sqrt Real.pi_pos.le]
      exact hpi2
    have hl := Real.log_lt_log (by norm_num) hmul
    rw [Real.log_mul hsqpi.ne' hsqpi.ne'] at hl
    linarith
  · by_contra hnot
    have hnot_le := not_lt.mp hnot
    set g : ℝ → ℝ := fun x => Real.log (Real.Gamma x)
    have ha01 := slope_mono_log_Gamma (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : (1 / 2 : ℝ) < (1 + p) / 2) (by linarith : (1 + p) / 2 < 1 / 2 + p)
    have ha12 := slope_mono_log_Gamma (by linarith : (0 : ℝ) < (1 + p) / 2)
      (by linarith : (1 + p) / 2 < 1 / 2 + p) (by linarith : 1 / 2 + p < 1)
    have ha23 := slope_mono_log_Gamma (by linarith : (0 : ℝ) < 1 / 2 + p)
      (by linarith : 1 / 2 + p < 1) (by linarith : (1 : ℝ) < 1 + p)
    have hd01 : (1 + p) / 2 - 1 / 2 = p / 2 := by ring
    have hd12 : 1 / 2 + p - (1 + p) / 2 = p / 2 := by ring
    have hd34 : 1 + p - 1 = p := by ring
    have hs03 : (g ((1 + p) / 2) - g (1 / 2)) / (p / 2) ≤ (g (1 + p) - g 1) / p := by
      have h := ha01.trans (ha12.trans ha23)
      rw [hd01, hd34] at h
      exact h
    have hs13 : (g (1 / 2 + p) - g ((1 + p) / 2)) / (p / 2) ≤ (g (1 + p) - g 1) / p := by
      have h := ha12.trans ha23
      rw [hd12, hd34] at h
      exact h
    have hlin1 : 2 * (g ((1 + p) / 2) - g (1 / 2)) ≤ g (1 + p) - g 1 := by
      have := (div_le_iff₀ (by linarith : 0 < p / 2)).mp hs03
      have hsimp : (g (1 + p) - g 1) / p * (p / 2) = (g (1 + p) - g 1) / 2 := by
        field_simp [hp₀.ne']
      linarith
    have hlin2 : 2 * (g (1 / 2 + p) - g ((1 + p) / 2)) ≤ g (1 + p) - g 1 := by
      have := (div_le_iff₀ (by linarith : 0 < p / 2)).mp hs13
      have hsimp : (g (1 + p) - g 1) / p * (p / 2) = (g (1 + p) - g 1) / 2 := by
        field_simp [hp₀.ne']
      linarith
    have hnot' : g (1 + p) - g (1 / 2 + p) ≤ g 1 - g (1 / 2) := by
      have hp1 : 1 + p = p + 1 := by ring
      have hp2 : 1 / 2 + p = p + 1 / 2 := by ring
      simpa only [g, hp1, hp2] using hnot_le
    have hmid_eq : g ((1 + p) / 2) - g (1 / 2) = g (1 / 2 + p) - g ((1 + p) / 2) := by linarith
    have hx32 : (3 / 2 : ℝ) ∈ Ioi 0 := by norm_num
    have hx32p : (3 / 2 + p : ℝ) ∈ Ioi 0 := by
      change 0 < 3 / 2 + p
      linarith
    have hconv_shift := Real.convexOn_log_Gamma.2 hx32 hx32p
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [Function.comp_apply, smul_eq_mul] at hconv_shift
    have hmid_pt : (1 / 2 : ℝ) * (3 / 2) + 1 / 2 * (3 / 2 + p) = (1 + p) / 2 + 1 := by ring
    have hright_pt : (3 / 2 + p : ℝ) = (1 / 2 + p) + 1 := by ring
    have hleft_pt : (3 / 2 : ℝ) = 1 / 2 + 1 := by ring
    rw [hmid_pt, hright_pt, hleft_pt] at hconv_shift
    change g ((1 + p) / 2 + 1) ≤ 1 / 2 * g (1 / 2 + 1) + 1 / 2 * g ((1 / 2 + p) + 1) at hconv_shift
    have fe1 : g ((1 + p) / 2 + 1) = g ((1 + p) / 2) + Real.log ((1 + p) / 2) :=
      log_Gamma_add_one (by linarith)
    have fe0 : g (1 / 2 + 1) = g (1 / 2) + Real.log (1 / 2) :=
      log_Gamma_add_one (by norm_num)
    have fe2 : g ((1 / 2 + p) + 1) = g (1 / 2 + p) + Real.log (1 / 2 + p) :=
      log_Gamma_add_one (by linarith)
    rw [fe1, fe0, fe2] at hconv_shift
    have hlog_ineq : 2 * Real.log ((1 + p) / 2) ≤ Real.log (1 / 2) + Real.log (1 / 2 + p) := by
      linarith
    have hlog_sq : Real.log (((1 + p) / 2) ^ 2) ≤ Real.log ((1 / 2) * (1 / 2 + p)) := by
      rw [Real.log_pow, Nat.cast_ofNat,
        Real.log_mul (by norm_num) (by linarith : (1 / 2 + p) ≠ 0)]
      exact hlog_ineq
    have hsq_le : ((1 + p) / 2) ^ 2 ≤ (1 / 2) * (1 / 2 + p) :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_sq
    nlinarith [sq_pos_of_pos hp₀]

theorem onePointTarget_le_mul_one_sub_two_div_pi {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) :
    OMA.S_arxiv_2611_27863.onePointTarget p ≤ p * (1 - 2 / Real.pi) := by
  unfold OMA.S_arxiv_2611_27863.onePointTarget
  have hstep := log_Gamma_half_step_mono (by linarith : 0 < p + 1 / 2)
    (by linarith : p + 1 / 2 ≤ 1)
  have hadd : p + 1 / 2 + 1 / 2 = p + 1 := by ring
  have h1 : (1 : ℝ) + 1 / 2 = 3 / 2 := by ring
  rw [hadd, h1, Real.Gamma_one, Real.log_one, sub_zero, log_Gamma_three_halves] at hstep
  have hGp : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp₀
  have hGph : 0 < Real.Gamma (p + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hGp1 : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hsqpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [← Real.log_div hGp1.ne' hGph.ne', ← Real.log_div hsqpi.ne' (by norm_num)] at hstep
  have hdiv_le : Real.Gamma (p + 1) / Real.Gamma (p + 1 / 2) ≤ Real.sqrt Real.pi / 2 :=
    (Real.log_le_log_iff (div_pos hGp1 hGph) (div_pos hsqpi (by norm_num))).mp hstep
  rw [Real.Gamma_add_one hp₀.ne', div_le_div_iff₀ hGph (by norm_num : (0 : ℝ) < 2)] at hdiv_le
  have hlower : p * (2 / Real.pi) ≤ Real.Gamma (p + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma p) := by
    rw [show p * (2 / Real.pi) = (2 * p) / Real.pi by ring,
      div_le_div_iff₀ Real.pi_pos (mul_pos hsqpi hGp)]
    have hpisq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    nlinarith [hdiv_le, hpisq]
  linarith

theorem onePointTarget_lt_half {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) :
    OMA.S_arxiv_2611_27863.onePointTarget p < p / 2 := by
  have hle := onePointTarget_le_mul_one_sub_two_div_pi hp₀ hp₁
  have hpi4 : Real.pi < 4 := by linarith [Real.pi_lt_d4]
  have : (1 / 2 : ℝ) < 2 / Real.pi := by
    rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]
    linarith
  nlinarith

lemma rpow_one_add_sub_one_nonneg {p u : ℝ} (hp₀ : 0 ≤ p) (hu : 0 ≤ u) :
    0 ≤ (1 + u) ^ p - 1 := by
  rw [sub_nonneg]
  exact Real.one_le_rpow (by linarith) hp₀

lemma rpow_one_add_sub_one_le_three_quarters {p u : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) (hu : 0 < u) :
    (1 + u) ^ p - 1 ≤ u ^ (3 / 4 : ℝ) / 2 := by
  have h1 : (1 + u) ^ p ≤ (1 + u) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hp₁
  rw [← Real.sqrt_eq_rpow] at h1
  have h2 : Real.sqrt (1 + u) - 1 = u / (Real.sqrt (1 + u) + 1) := by
    have hpos : 0 < Real.sqrt (1 + u) + 1 := by positivity
    rw [eq_div_iff hpos.ne']
    calc (Real.sqrt (1 + u) - 1) * (Real.sqrt (1 + u) + 1)
        = Real.sqrt (1 + u) * Real.sqrt (1 + u) - 1 := by ring
      _ = (1 + u) - 1 := by rw [Real.mul_self_sqrt (by linarith)]
      _ = u := by ring
  have hq : 2 * u ^ (1 / 4 : ℝ) ≤ Real.sqrt (1 + u) + 1 := by
    have hsq : u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) = Real.sqrt u := by
      rw [← Real.rpow_add hu, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by ring, Real.sqrt_eq_rpow]
    have ham : 2 * u ^ (1 / 4 : ℝ) ≤ Real.sqrt u + 1 := by
      nlinarith [sq_nonneg (u ^ (1 / 4 : ℝ) - 1), hsq]
    have hmono : Real.sqrt u ≤ Real.sqrt (1 + u) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have h3 : u / (Real.sqrt (1 + u) + 1) ≤ u / (2 * u ^ (1 / 4 : ℝ)) :=
    div_le_div_of_nonneg_left hu.le (by positivity) hq
  have h4 : u / (2 * u ^ (1 / 4 : ℝ)) = u ^ (3 / 4 : ℝ) / 2 := by
    have hsplit : u = u ^ (3 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hu, show (3 / 4 : ℝ) + 1 / 4 = 1 by ring, Real.rpow_one]
    have hpos : 0 < 2 * u ^ (1 / 4 : ℝ) := by positivity
    rw [div_eq_div_iff hpos.ne' (by norm_num)]
    calc u * 2 = (u ^ (3 / 4 : ℝ) * u ^ (1 / 4 : ℝ)) * 2 := by rw [← hsplit]
      _ = u ^ (3 / 4 : ℝ) * (2 * u ^ (1 / 4 : ℝ)) := by ring
  linarith

lemma bernoulli_div_one_add_le_rpow_sub_one {p u : ℝ} (hp₀ : 0 < p) (hu : 0 < u) :
    p * u / (1 + u) ≤ (1 + u) ^ p - 1 := by
  have hqpos : 0 < p + 1 := by linarith
  have hw1 : 0 ≤ 1 / (p + 1) := by positivity
  have hw2 : 0 ≤ p / (p + 1) := by positivity
  have hwsum : 1 / (p + 1) + p / (p + 1) = 1 := by field_simp [hqpos.ne']; ring
  have ham := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (by positivity : 0 ≤ 1 + (p + 1) * u) (by norm_num : (0 : ℝ) ≤ 1) hwsum
  rw [Real.one_rpow, mul_one] at ham
  have hrhs : 1 / (p + 1) * (1 + (p + 1) * u) + p / (p + 1) * 1 = 1 + u := by
    field_simp [hqpos.ne']; ring
  rw [hrhs] at ham
  have hpow := Real.rpow_le_rpow (by positivity) ham hqpos.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hqpos.ne', Real.rpow_one,
    Real.rpow_add (by positivity : 0 < 1 + u), Real.rpow_one] at hpow
  rw [div_le_iff₀ (by positivity : 0 < 1 + u)]
  linarith

lemma integrableOn_exp_neg_mul_rpow {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IntegrableOn (fun u : ℝ => Real.exp (-r * u) * u ^ (s - 1)) (Ioi 0) := by
  have hbase : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Ioi (r * 0)) := by
    rw [mul_zero]
    exact Real.GammaIntegral_convergent hs
  have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) 0 hr).mpr hbase
  have hscaled : IntegrableOn
      (fun u : ℝ => r ^ (-(s - 1)) * (Real.exp (-(r * u)) * (r * u) ^ (s - 1))) (Ioi 0) :=
    Integrable.const_mul hcomp _
  refine hscaled.congr_fun (fun u hu => ?_) measurableSet_Ioi
  have hu' : 0 < u := mem_Ioi.mp hu
  dsimp only
  rw [Real.mul_rpow hr.le hu'.le, show -r * u = -(r * u) by ring]
  have hrc : r ^ (-(s - 1)) * r ^ (s - 1) = 1 := by
    rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
  calc r ^ (-(s - 1)) * (Real.exp (-(r * u)) * (r ^ (s - 1) * u ^ (s - 1)))
      = (r ^ (-(s - 1)) * r ^ (s - 1)) * (Real.exp (-(r * u)) * u ^ (s - 1)) := by ring
    _ = Real.exp (-(r * u)) * u ^ (s - 1) := by rw [hrc, one_mul]

lemma integral_exp_neg_mul_rpow {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∫ u in Ioi (0 : ℝ), Real.exp (-r * u) * u ^ (s - 1)) = r ^ (-s) * Real.Gamma s := by
  have hcongr : EqOn (fun u : ℝ => Real.exp (-r * u) * u ^ (s - 1))
      (fun u : ℝ => r ^ (1 - s) * (Real.exp (-(r * u)) * (r * u) ^ (s - 1))) (Ioi 0) := by
    intro u hu
    have hu' : 0 < u := mem_Ioi.mp hu
    dsimp only
    rw [Real.mul_rpow hr.le hu'.le, show -r * u = -(r * u) by ring]
    have hrc : r ^ (1 - s) * r ^ (s - 1) = 1 := by
      rw [← Real.rpow_add hr, show 1 - s + (s - 1) = 0 by ring, Real.rpow_zero]
    calc Real.exp (-(r * u)) * u ^ (s - 1)
        = (r ^ (1 - s) * r ^ (s - 1)) * (Real.exp (-(r * u)) * u ^ (s - 1)) := by rw [hrc, one_mul]
      _ = r ^ (1 - s) * (Real.exp (-(r * u)) * (r ^ (s - 1) * u ^ (s - 1))) := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) 0 hr
  rw [mul_zero, smul_eq_mul, ← Real.Gamma_eq_integral hs] at hsub
  rw [hsub, ← mul_assoc]
  congr 1
  rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]
  congr 1
  ring

lemma integrableOn_onePointIntegrand {p r : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) (hr : 0 < r) :
    IntegrableOn
      (fun u : ℝ => Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1)) (Ioi 0) := by
  have hdom : IntegrableOn (fun u : ℝ => (1 / 2 : ℝ) * (Real.exp (-r * u) * u ^ ((1 / 4 : ℝ) - 1))) (Ioi 0) :=
    Integrable.const_mul (integrableOn_exp_neg_mul_rpow hr (by norm_num : (0 : ℝ) < 1 / 4)) _
  refine Integrable.mono' hdom ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    have hu' : 0 < u := mem_Ioi.mp hu
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
    · exact Real.continuousAt_rpow_const u (-(3 / 2 : ℝ)) (Or.inl hu'.ne')
    · exact (Real.continuousAt_rpow_const (1 + u) p (Or.inl (by linarith))).comp
        (continuous_const.add continuous_id).continuousAt |>.sub continuousAt_const
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
    have hu' : 0 < u := mem_Ioi.mp hu
    have hnn : 0 ≤ Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1) :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu'.le _))
        (rpow_one_add_sub_one_nonneg hp₀.le hu'.le)
    rw [Real.norm_of_nonneg hnn]
    have hbound := rpow_one_add_sub_one_le_three_quarters hp₀ hp₁ hu'
    have hexp_u : u ^ (-(3 / 2 : ℝ)) * (u ^ (3 / 4 : ℝ) / 2) = (1 / 2) * u ^ ((1 / 4 : ℝ) - 1) := by
      have : u ^ (-(3 / 2 : ℝ)) * u ^ (3 / 4 : ℝ) = u ^ ((1 / 4 : ℝ) - 1) := by
        rw [← Real.rpow_add hu']
        congr 1
        ring
      calc u ^ (-(3 / 2 : ℝ)) * (u ^ (3 / 4 : ℝ) / 2)
          = (1 / 2) * (u ^ (-(3 / 2 : ℝ)) * u ^ (3 / 4 : ℝ)) := by ring
        _ = (1 / 2) * u ^ ((1 / 4 : ℝ) - 1) := by rw [this]
    calc Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1)
        ≤ Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * (u ^ (3 / 4 : ℝ) / 2) := by gcongr
      _ = (1 / 2) * (Real.exp (-r * u) * u ^ ((1 / 4 : ℝ) - 1)) := by
          calc Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * (u ^ (3 / 4 : ℝ) / 2)
              = Real.exp (-r * u) * (u ^ (-(3 / 2 : ℝ)) * (u ^ (3 / 4 : ℝ) / 2)) := by ring
            _ = Real.exp (-r * u) * ((1 / 2) * u ^ ((1 / 4 : ℝ) - 1)) := by rw [hexp_u]
            _ = (1 / 2) * (Real.exp (-r * u) * u ^ ((1 / 4 : ℝ) - 1)) := by ring

theorem onePointIntegral_le_quarter_pow {p r : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) (hr : 0 < r) :
    OMA.S_arxiv_2611_27863.onePointIntegral p r ≤
      Real.Gamma (1 / 4) / (4 * Real.sqrt Real.pi) * r ^ (1 / 4 : ℝ) := by
  unfold OMA.S_arxiv_2611_27863.onePointIntegral
  have hint1 := integrableOn_onePointIntegrand hp₀ hp₁ hr
  have hint2 : IntegrableOn (fun u : ℝ => (1 / 2 : ℝ) * (Real.exp (-r * u) * u ^ ((1 / 4 : ℝ) - 1))) (Ioi 0) :=
    Integrable.const_mul (integrableOn_exp_neg_mul_rpow hr (by norm_num : (0 : ℝ) < 1 / 4)) _
  have hle_int :
      (∫ u in Ioi (0 : ℝ), Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1)) ≤
        ∫ u in Ioi (0 : ℝ), (1 / 2 : ℝ) * (Real.exp (-r * u) * u ^ ((1 / 4 : ℝ) - 1)) := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun u hu => ?_
    have hu' : 0 < u := mem_Ioi.mp hu
    have hbound := rpow_one_add_sub_one_le_three_quarters hp₀ hp₁ hu'
    have hexp_u : u ^ (-(3 / 2 : ℝ)) * (u ^ (3 / 4 : ℝ) / 2) = (1 / 2) * u ^ ((1 / 4 : ℝ) - 1) := by
      have : u ^ (-(3 / 2 : ℝ)) * u ^ (3 / 4 : ℝ) = u ^ ((1 / 4 : ℝ) - 1) := by
        rw [← Real.rpow_add hu']
        congr 1
        ring
      calc u ^ (-(3 / 2 : ℝ)) * (u ^ (3 / 4 : ℝ) / 2)
          = (1 / 2) * (u ^ (-(3 / 2 : ℝ)) * u ^ (3 / 4 : ℝ)) := by ring
        _ = (1 / 2) * u ^ ((1 / 4 : ℝ) - 1) := by rw [this]
    calc Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1)
        ≤ Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * (u ^ (3 / 4 : ℝ) / 2) := by gcongr
      _ = (1 / 2) * (Real.exp (-r * u) * u ^ ((1 / 4 : ℝ) - 1)) := by
          calc Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * (u ^ (3 / 4 : ℝ) / 2)
              = Real.exp (-r * u) * (u ^ (-(3 / 2 : ℝ)) * (u ^ (3 / 4 : ℝ) / 2)) := by ring
            _ = Real.exp (-r * u) * ((1 / 2) * u ^ ((1 / 4 : ℝ) - 1)) := by rw [hexp_u]
            _ = (1 / 2) * (Real.exp (-r * u) * u ^ ((1 / 4 : ℝ) - 1)) := by ring
  rw [integral_const_mul, integral_exp_neg_mul_rpow hr (by norm_num : (0 : ℝ) < 1 / 4)] at hle_int
  have hcoef : 0 ≤ Real.sqrt r / (2 * Real.sqrt Real.pi) := by positivity
  have hm := mul_le_mul_of_nonneg_left hle_int hcoef
  have hrr : Real.sqrt r * r ^ (-(1 / 4 : ℝ)) = r ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hr]
    congr 1
    ring
  calc Real.sqrt r / (2 * Real.sqrt Real.pi) *
        ∫ u in Ioi (0 : ℝ), Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1)
      ≤ Real.sqrt r / (2 * Real.sqrt Real.pi) * (1 / 2 * (r ^ (-(1 / 4 : ℝ)) * Real.Gamma (1 / 4))) := hm
    _ = Real.Gamma (1 / 4) / (4 * Real.sqrt Real.pi) * (Real.sqrt r * r ^ (-(1 / 4 : ℝ))) := by ring
    _ = Real.Gamma (1 / 4) / (4 * Real.sqrt Real.pi) * r ^ (1 / 4 : ℝ) := by rw [hrr]

theorem onePointIntegral_eq_rescaled {p r : ℝ} (hr : 0 < r) :
    OMA.S_arxiv_2611_27863.onePointIntegral p r =
      1 / (2 * Real.sqrt Real.pi) *
        ∫ v in Ioi (0 : ℝ), Real.exp (-v) * v ^ (-(3 / 2 : ℝ)) * (r * ((1 + v / r) ^ p - 1)) := by
  unfold OMA.S_arxiv_2611_27863.onePointIntegral
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun v : ℝ => Real.exp (-v) * v ^ (-(3 / 2 : ℝ)) * (r * ((1 + v / r) ^ p - 1))) 0 hr
  rw [mul_zero, smul_eq_mul] at hsub
  have hcongr : EqOn
      (fun u : ℝ => Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1))
      (fun u : ℝ => r ^ (1 / 2 : ℝ) *
        (Real.exp (-(r * u)) * (r * u) ^ (-(3 / 2 : ℝ)) * (r * ((1 + r * u / r) ^ p - 1)))) (Ioi 0) := by
    intro u hu
    have hu' : 0 < u := mem_Ioi.mp hu
    dsimp only
    rw [Real.mul_rpow hr.le hu'.le, mul_div_cancel_left₀ u hr.ne', show -r * u = -(r * u) by ring]
    have hpow : r ^ (1 / 2 : ℝ) * (r ^ (-(3 / 2 : ℝ)) * r) = 1 := by
      calc r ^ (1 / 2 : ℝ) * (r ^ (-(3 / 2 : ℝ)) * r)
          = (r ^ (1 / 2 : ℝ) * r ^ (-(3 / 2 : ℝ))) * r ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
        _ = r ^ (0 : ℝ) := by
            rw [← Real.rpow_add hr, ← Real.rpow_add hr]
            congr 1
            ring
        _ = 1 := Real.rpow_zero r
    calc Real.exp (-(r * u)) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1)
        = (r ^ (1 / 2 : ℝ) * (r ^ (-(3 / 2 : ℝ)) * r)) *
            (Real.exp (-(r * u)) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1)) := by rw [hpow, one_mul]
      _ = r ^ (1 / 2 : ℝ) * (Real.exp (-(r * u)) * (r ^ (-(3 / 2 : ℝ)) * u ^ (-(3 / 2 : ℝ))) *
            (r * ((1 + u) ^ p - 1))) := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hsub, ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt r * (Real.sqrt r * r⁻¹) = 1 := by
    rw [← mul_assoc, Real.mul_self_sqrt hr.le, mul_inv_cancel₀ hr.ne']
  calc Real.sqrt r / (2 * Real.sqrt Real.pi) *
        (Real.sqrt r * (r⁻¹ * ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (-(3 / 2 : ℝ)) * (r * ((1 + x / r) ^ p - 1))))
      = (Real.sqrt r * (Real.sqrt r * r⁻¹)) *
          (1 / (2 * Real.sqrt Real.pi) *
            ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (-(3 / 2 : ℝ)) * (r * ((1 + x / r) ^ p - 1))) := by ring
    _ = 1 / (2 * Real.sqrt Real.pi) *
          ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (-(3 / 2 : ℝ)) * (r * ((1 + x / r) ^ p - 1)) := by
        rw [hsq, one_mul]

lemma strictMono_rescaled_kernel {p v : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hv : 0 < v) :
    StrictMonoOn (fun r : ℝ => r * ((1 + v / r) ^ p - 1)) (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₁' : 0 < r₁ := mem_Ioi.mp hr₁
  have hr₂' : 0 < r₂ := mem_Ioi.mp hr₂
  have hb : 0 < r₁ / r₂ := div_pos hr₁' hr₂'
  have ha : 0 < 1 - r₁ / r₂ := sub_pos.mpr ((div_lt_one hr₂').mpr hlt)
  have hne : (1 : ℝ) ≠ 1 + v / r₁ := by
    have : 0 < v / r₁ := div_pos hv hr₁'
    linarith
  have hx1 : (1 : ℝ) ∈ Ici 0 := by norm_num
  have hx2 : (1 + v / r₁ : ℝ) ∈ Ici 0 := by
    change 0 ≤ 1 + v / r₁
    positivity
  have hconc := (Real.strictConcaveOn_rpow hp₀ hp₁).2 hx1 hx2 hne ha hb (by ring)
  simp only [smul_eq_mul, Real.one_rpow, mul_one] at hconc
  have hcomb : 1 - r₁ / r₂ + r₁ / r₂ * (1 + v / r₁) = 1 + v / r₂ := by
    field_simp [hr₁'.ne', hr₂'.ne']
    ring
  rw [hcomb] at hconc
  have hdiv : r₁ / r₂ * ((1 + v / r₁) ^ p - 1) < (1 + v / r₂) ^ p - 1 := by linarith
  have hmul := mul_lt_mul_of_pos_left hdiv hr₂'
  have hleft : r₂ * (r₁ / r₂ * ((1 + v / r₁) ^ p - 1)) = r₁ * ((1 + v / r₁) ^ p - 1) := by
    field_simp [hr₂'.ne']
  dsimp only
  linarith

lemma integrableOn_rescaled_integrand {p r : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) (hr : 0 < r) :
    IntegrableOn
      (fun v : ℝ => Real.exp (-v) * v ^ (-(3 / 2 : ℝ)) * (r * ((1 + v / r) ^ p - 1))) (Ioi 0) := by
  have hint := integrableOn_onePointIntegrand hp₀ hp₁ hr
  have hscaled : IntegrableOn
      (fun u : ℝ => r ^ (-(1 / 2 : ℝ)) *
        (Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1))) (Ioi 0) :=
    Integrable.const_mul hint _
  have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
    (fun v : ℝ => Real.exp (-v) * v ^ (-(3 / 2 : ℝ)) * (r * ((1 + v / r) ^ p - 1))) 0 hr).mp
  rw [mul_zero] at hcomp
  refine hcomp (hscaled.congr_fun (fun u hu => ?_) measurableSet_Ioi)
  have hu' : 0 < u := mem_Ioi.mp hu
  dsimp only
  rw [Real.mul_rpow hr.le hu'.le, mul_div_cancel_left₀ u hr.ne', show -r * u = -(r * u) by ring]
  have hpow : r ^ (-(1 / 2 : ℝ)) = r ^ (-(3 / 2 : ℝ)) * r := by
    calc r ^ (-(1 / 2 : ℝ)) = r ^ (-(3 / 2 : ℝ) + 1) := by congr 1; ring
      _ = r ^ (-(3 / 2 : ℝ)) * r ^ (1 : ℝ) := Real.rpow_add hr _ _
      _ = r ^ (-(3 / 2 : ℝ)) * r := by rw [Real.rpow_one]
  rw [hpow]
  ring

theorem strictMonoOn_onePointIntegral {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) :
    StrictMonoOn (OMA.S_arxiv_2611_27863.onePointIntegral p) (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₁' : 0 < r₁ := mem_Ioi.mp hr₁
  have hr₂' : 0 < r₂ := mem_Ioi.mp hr₂
  rw [onePointIntegral_eq_rescaled hr₁', onePointIntegral_eq_rescaled hr₂']
  have hcoef : 0 < 1 / (2 * Real.sqrt Real.pi) := by positivity
  refine mul_lt_mul_of_pos_left ?_ hcoef
  have hint1 := integrableOn_rescaled_integrand hp₀ hp₁ hr₁'
  have hint2 := integrableOn_rescaled_integrand hp₀ hp₁ hr₂'
  rw [← sub_pos, ← integral_sub hint2 hint1]
  set diff : ℝ → ℝ := fun v =>
    Real.exp (-v) * v ^ (-(3 / 2 : ℝ)) * (r₂ * ((1 + v / r₂) ^ p - 1)) -
      Real.exp (-v) * v ^ (-(3 / 2 : ℝ)) * (r₁ * ((1 + v / r₁) ^ p - 1))
  have hdiff_int : IntegrableOn diff (Ioi 0) := hint2.sub hint1
  have hpos_pt : ∀ v ∈ Ioi (0 : ℝ), 0 < diff v := by
    intro v hv
    have hv' : 0 < v := mem_Ioi.mp hv
    have hk := strictMono_rescaled_kernel hp₀ (by linarith) hv' hr₁ hr₂ hlt
    dsimp [diff]
    have hfac : 0 < Real.exp (-v) * v ^ (-(3 / 2 : ℝ)) :=
      mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hv' _)
    nlinarith
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun v hv => (hpos_pt v hv).le))
    hdiff_int]
  have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support diff ∩ Ioi 0 := by
    intro v hv
    exact ⟨(hpos_pt v hv.1).ne', hv.1⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]
  simp

theorem continuousOn_onePointIntegral {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) :
    ContinuousOn (OMA.S_arxiv_2611_27863.onePointIntegral p) (Ioi 0) := by
  intro r₀ hr₀
  have hr₀' : 0 < r₀ := mem_Ioi.mp hr₀
  refine ContinuousAt.continuousWithinAt ?_
  set R : ℝ := r₀ + 1
  have hR : 0 < R := by linarith
  set F : ℝ → ℝ → ℝ := fun r v =>
    Real.exp (-v) * v ^ (-(3 / 2 : ℝ)) * (r * ((1 + v / r) ^ p - 1))
  set bound : ℝ → ℝ := fun v =>
    Real.exp (-v) * v ^ (-(3 / 2 : ℝ)) * (R * ((1 + v / R) ^ p - 1))
  have hbound_int : IntegrableOn bound (Ioi 0) := integrableOn_rescaled_integrand hp₀ hp₁ hR
  have h_tendsto_int : Tendsto (fun r => ∫ v in Ioi (0 : ℝ), F r v) (𝓝 r₀)
      (𝓝 (∫ v in Ioi (0 : ℝ), F r₀ v)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [Ioo_mem_nhds (by linarith : r₀ / 2 < r₀) (by linarith : r₀ < R)] with r hr
      exact (integrableOn_rescaled_integrand hp₀ hp₁ (by linarith [hr.1])).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhds (by linarith : r₀ / 2 < r₀) (by linarith : r₀ < R)] with r hr
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun v hv => ?_)
      have hv' : 0 < v := mem_Ioi.mp hv
      have hr' : 0 < r := by linarith [hr.1]
      have hnn : 0 ≤ F r v := by
        dsimp [F]
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hv'.le _))
          (mul_nonneg hr'.le (rpow_one_add_sub_one_nonneg hp₀.le (div_nonneg hv'.le hr'.le)))
      rw [Real.norm_of_nonneg hnn]
      have hk := (strictMono_rescaled_kernel hp₀ (by linarith) hv').monotoneOn
        (mem_Ioi.mpr hr') (mem_Ioi.mpr hR) hr.2.le
      dsimp [F, bound]
      exact mul_le_mul_of_nonneg_left hk
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hv'.le _))
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun v hv => ?_)
      have hv' : 0 < v := mem_Ioi.mp hv
      dsimp [F]
      have h_inner : ContinuousAt (fun r : ℝ => 1 + v / r) r₀ :=
        continuousAt_const.add (continuousAt_const.div continuousAt_id hr₀'.ne')
      have h_rpow : ContinuousAt (fun r : ℝ => (1 + v / r) ^ p) r₀ :=
        h_inner.rpow continuousAt_const (Or.inl (by positivity))
      exact (continuousAt_const.mul (continuousAt_id.mul (h_rpow.sub continuousAt_const))).tendsto
  have h_scaled := h_tendsto_int.const_mul (1 / (2 * Real.sqrt Real.pi))
  rw [← onePointIntegral_eq_rescaled hr₀'] at h_scaled
  exact h_scaled.congr' (by
    filter_upwards [Ioi_mem_nhds hr₀'] with r hr
    exact (onePointIntegral_eq_rescaled hr).symm)

theorem onePointTarget_lt_onePointIntegral_one {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) :
    OMA.S_arxiv_2611_27863.onePointTarget p < OMA.S_arxiv_2611_27863.onePointIntegral p 1 := by
  have htgt := onePointTarget_le_mul_one_sub_two_div_pi hp₀ hp₁
  unfold OMA.S_arxiv_2611_27863.onePointIntegral
  rw [Real.sqrt_one, one_div]
  have hint_rhs := integrableOn_onePointIntegrand hp₀ hp₁ zero_lt_one
  set c : ℝ := p * (4 / 5) * Real.exp (1 / 5)
  have hint_lhs : IntegrableOn (fun u : ℝ => c * (Real.exp (-(9 / 5 : ℝ) * u) * u ^ ((1 / 2 : ℝ) - 1))) (Ioi 0) :=
    Integrable.const_mul (integrableOn_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 9 / 5) (by norm_num : (0 : ℝ) < 1 / 2)) c
  have hle_int :
      (∫ u in Ioi (0 : ℝ), c * (Real.exp (-(9 / 5 : ℝ) * u) * u ^ ((1 / 2 : ℝ) - 1))) ≤
        ∫ u in Ioi (0 : ℝ), Real.exp (-1 * u) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1) := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun u hu => ?_
    have hu' : 0 < u := mem_Ioi.mp hu
    have hbern := bernoulli_div_one_add_le_rpow_sub_one hp₀ hu'
    have hexp_bound : 4 / 5 * Real.exp (1 / 5) * Real.exp (-(4 / 5 : ℝ) * u) ≤ 1 / (1 + u) := by
      have h1 := Real.add_one_le_exp (4 / 5 * u - 1 / 5)
      have h2 : 4 / 5 * u - 1 / 5 + 1 = 4 / 5 * (1 + u) := by ring
      rw [h2] at h1
      rw [le_div_iff₀ (by linarith : 0 < 1 + u)]
      calc 4 / 5 * Real.exp (1 / 5) * Real.exp (-(4 / 5 : ℝ) * u) * (1 + u)
          = (4 / 5 * (1 + u)) * Real.exp (1 / 5) * Real.exp (-(4 / 5 : ℝ) * u) := by ring
        _ ≤ Real.exp (4 / 5 * u - 1 / 5) * Real.exp (1 / 5) * Real.exp (-(4 / 5 : ℝ) * u) := by gcongr
        _ = Real.exp ((4 / 5 * u - 1 / 5) + 1 / 5 + (-(4 / 5 : ℝ) * u)) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ = 1 := by ring_nf; exact Real.exp_zero
    have hcomb : p * u * (4 / 5 * Real.exp (1 / 5) * Real.exp (-(4 / 5 : ℝ) * u)) ≤ (1 + u) ^ p - 1 := by
      calc p * u * (4 / 5 * Real.exp (1 / 5) * Real.exp (-(4 / 5 : ℝ) * u))
          ≤ p * u * (1 / (1 + u)) := by gcongr
        _ = p * u / (1 + u) := by ring
        _ ≤ (1 + u) ^ p - 1 := hbern
    have hu_pow : u ^ (-(3 / 2 : ℝ)) * u = u ^ ((1 / 2 : ℝ) - 1) := by
      calc u ^ (-(3 / 2 : ℝ)) * u
          = u ^ (-(3 / 2 : ℝ)) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = u ^ (-(3 / 2 : ℝ) + 1) := (Real.rpow_add hu' _ _).symm
        _ = u ^ ((1 / 2 : ℝ) - 1) := by congr 1; ring
    have hexp_prod : Real.exp (-1 * u) * Real.exp (-(4 / 5 : ℝ) * u) = Real.exp (-(9 / 5 : ℝ) * u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc c * (Real.exp (-(9 / 5 : ℝ) * u) * u ^ ((1 / 2 : ℝ) - 1))
        = Real.exp (-1 * u) * u ^ (-(3 / 2 : ℝ)) *
            (p * u * (4 / 5 * Real.exp (1 / 5) * Real.exp (-(4 / 5 : ℝ) * u))) := by
          dsimp [c]
          rw [← hu_pow, ← hexp_prod]
          ring
      _ ≤ Real.exp (-1 * u) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1) := by gcongr
  rw [integral_const_mul, integral_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 9 / 5)
    (by norm_num : (0 : ℝ) < 1 / 2), Real.Gamma_one_half_eq] at hle_int
  have h95 : (9 / 5 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 5 / 3 := by
    have hinv : (9 / 5 : ℝ) ^ (-(1 / 2 : ℝ)) = ((5 / 9 : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [show (9 / 5 : ℝ) = (5 / 9 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg_one (_ ^ _), ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rw [hinv, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5),
      show Real.sqrt 9 = 3 by norm_num]
  rw [h95] at hle_int
  have hsqpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hmul := mul_le_mul_of_nonneg_left hle_int (by positivity : 0 ≤ (2 * Real.sqrt Real.pi)⁻¹)
  have hlhs_simp :
      (2 * Real.sqrt Real.pi)⁻¹ * (c * (Real.sqrt 5 / 3 * Real.sqrt Real.pi)) =
        p * (2 * Real.sqrt 5 / 15 * Real.exp (1 / 5)) := by
    dsimp [c]
    field_simp [hsqpi.ne']
    ring
  rw [hlhs_simp] at hmul
  have hexp15 : (61 / 50 : ℝ) ≤ Real.exp (1 / 5) := by
    have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5)
    linarith
  have hnum_strict : 1 - 2 / Real.pi < 2 * Real.sqrt 5 / 15 * Real.exp (1 / 5) := by
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    have h1 : 1 - 2 / Real.pi < 1 - 2 / 3.1416 := by
      have : 2 / 3.1416 < 2 / Real.pi :=
        div_lt_div_of_pos_left (by norm_num) Real.pi_pos hpi
      linarith
    have h2 : 1 - 2 / 3.1416 < 2 * Real.sqrt 5 / 15 * (61 / 50) := by
      have hsq5 : (11416 / 31416 : ℝ) / (122 / 750) < Real.sqrt 5 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      linarith
    have h3 : 2 * Real.sqrt 5 / 15 * (61 / 50) ≤ 2 * Real.sqrt 5 / 15 * Real.exp (1 / 5) := by
      gcongr
    exact h1.trans (h2.trans_le h3)
  have hp_strict : p * (1 - 2 / Real.pi) < p * (2 * Real.sqrt 5 / 15 * Real.exp (1 / 5)) :=
    mul_lt_mul_of_pos_left hnum_strict hp₀
  exact htgt.trans_lt (hp_strict.trans_le hmul)

theorem exists_unique_calibration {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) :
    ∃! r : ℝ, 0 < r ∧
      OMA.S_arxiv_2611_27863.onePointIntegral p r = OMA.S_arxiv_2611_27863.onePointTarget p := by
  have htgt_pos := onePointTarget_pos hp₀ hp₁
  have htgt_lt := onePointTarget_lt_onePointIntegral_one hp₀ hp₁
  set C : ℝ := Real.Gamma (1 / 4) / (4 * Real.sqrt Real.pi) + 1
  have hC : 0 < C := by
    have : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  set t : ℝ := min (1 / 2) ((OMA.S_arxiv_2611_27863.onePointTarget p / (2 * C)) ^ (4 : ℕ))
  have ht_pos : 0 < t := by positivity
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_val : OMA.S_arxiv_2611_27863.onePointIntegral p t <
      OMA.S_arxiv_2611_27863.onePointTarget p := by
    have hle := onePointIntegral_le_quarter_pow hp₀ hp₁ ht_pos
    have ht_le : t ≤ (OMA.S_arxiv_2611_27863.onePointTarget p / (2 * C)) ^ (4 : ℕ) := min_le_right _ _
    have hpow_le : t ^ (1 / 4 : ℝ) ≤ OMA.S_arxiv_2611_27863.onePointTarget p / (2 * C) := by
      have hbase_nn : 0 ≤ OMA.S_arxiv_2611_27863.onePointTarget p / (2 * C) := by positivity
      calc t ^ (1 / 4 : ℝ)
          ≤ ((OMA.S_arxiv_2611_27863.onePointTarget p / (2 * C)) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow ht_pos.le ht_le (by norm_num)
        _ = OMA.S_arxiv_2611_27863.onePointTarget p / (2 * C) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]
            norm_num
    have hC1 : Real.Gamma (1 / 4) / (4 * Real.sqrt Real.pi) < C := by
      dsimp [C]; linarith
    have hrpow_pos : 0 < t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ht_pos _
    calc OMA.S_arxiv_2611_27863.onePointIntegral p t
        ≤ Real.Gamma (1 / 4) / (4 * Real.sqrt Real.pi) * t ^ (1 / 4 : ℝ) := hle
      _ < C * t ^ (1 / 4 : ℝ) := mul_lt_mul_of_pos_right hC1 hrpow_pos
      _ ≤ C * (OMA.S_arxiv_2611_27863.onePointTarget p / (2 * C)) :=
          mul_le_mul_of_nonneg_left hpow_le hC.le
      _ = OMA.S_arxiv_2611_27863.onePointTarget p / 2 := by field_simp [hC.ne']
      _ < OMA.S_arxiv_2611_27863.onePointTarget p := by linarith
  have hcont : ContinuousOn (OMA.S_arxiv_2611_27863.onePointIntegral p) (Icc t 1) :=
    (continuousOn_onePointIntegral hp₀ hp₁).mono (fun x hx => lt_of_lt_of_le ht_pos hx.1)
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc ht_lt_one.le hcont
    ⟨ht_val.le, htgt_lt.le⟩
  have hr_pos : 0 < r := lt_of_lt_of_le ht_pos hr_mem.1
  exact ⟨r, ⟨hr_pos, hr_eq⟩, fun r' hr' =>
    (strictMonoOn_onePointIntegral hp₀ hp₁).injOn hr'.1 hr_pos (hr'.2.trans hr_eq.symm)⟩

theorem calibration_lt_one {p r : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) (hr : 0 < r)
    (heq : OMA.S_arxiv_2611_27863.onePointIntegral p r = OMA.S_arxiv_2611_27863.onePointTarget p) :
    r < 1 := by
  by_contra hge
  have hge' := not_lt.mp hge
  have hle : OMA.S_arxiv_2611_27863.onePointIntegral p 1 ≤
      OMA.S_arxiv_2611_27863.onePointIntegral p r :=
    (strictMonoOn_onePointIntegral hp₀ hp₁).monotoneOn
      (show (1 : ℝ) ∈ Ioi 0 by norm_num) hr hge'
  linarith [onePointTarget_lt_onePointIntegral_one hp₀ hp₁]

/-! ### Pillar 2: Spectral Invertibility, Symmetry, and Sabot's Ward Identity -/

theorem energyMatrix_isSymm {n : ℕ} (G : SimpleGraph (Fin n)) (E disorder : ℝ) :
    (OMA.S_arxiv_2611_27863.energyMatrix G E disorder).IsSymm := by
  classical
  unfold OMA.S_arxiv_2611_27863.energyMatrix
  ext i j
  simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply]
  have hlap : (G.lapMatrix ℂ) j i = (G.lapMatrix ℂ) i j :=
    congr_fun (congr_fun (G.isSymm_lapMatrix (R := ℂ)) i) j
  rw [hlap]
  by_cases hij : i = j <;> simp [hij, eq_comm]

theorem energyMatrix_isHermitian {n : ℕ} (G : SimpleGraph (Fin n)) (E disorder : ℝ) :
    (OMA.S_arxiv_2611_27863.energyMatrix G E disorder).IsHermitian := by
  classical
  ext i j
  change star (((disorder : ℂ)⁻¹) * ((G.lapMatrix ℂ) j i - (E : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) j i)) =
    ((disorder : ℂ)⁻¹) * ((G.lapMatrix ℂ) i j - (E : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i j)
  have hlap : star ((G.lapMatrix ℂ) j i) = (G.lapMatrix ℂ) i j :=
    congr_fun (congr_fun (G.isHermitian_lapMatrix (R := ℂ)) i) j
  rw [star_mul', star_sub, star_mul', hlap]
  by_cases hij : i = j <;> simp [hij, eq_comm, Matrix.one_apply]

lemma im_star_dotProduct_shifted_resolvent {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hHerm : H.IsHermitian) (v : Fin n → ℝ) (δ : ℝ) (z : Fin n → ℂ) :
    (star z ⬝ᵥ (H + Matrix.diagonal (fun i => (v i : ℂ)) +
      ((δ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec z).im =
      δ * ∑ i : Fin n, ‖z i‖ ^ 2 := by
  have hdiagH : (Matrix.diagonal (fun i : Fin n => (v i : ℂ))).IsHermitian := by
    ext i j
    by_cases h : i = j <;> simp [h, eq_comm]
  have hB : (H + Matrix.diagonal (fun i => (v i : ℂ))).IsHermitian := hHerm.add hdiagH
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_im]
  have himB : (star z ⬝ᵥ (H + Matrix.diagonal (fun i => (v i : ℂ))).mulVec z).im = 0 :=
    hB.im_star_dotProduct_mulVec_self z
  rw [himB, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hnorm : star z ⬝ᵥ z = ∑ i : Fin n, ((‖z i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm, ← Complex.ofReal_sum, Complex.mul_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]
  ring

theorem isUnit_shifted_resolvent {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hHerm : H.IsHermitian) (v : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsUnit (H + Matrix.diagonal (fun i => (v i : ℂ)) +
      ((δ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  set A := H + Matrix.diagonal (fun i => (v i : ℂ)) +
    ((δ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hsub : A.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have him0 : (star (x - y) ⬝ᵥ A.mulVec (x - y)).im = 0 := by
    rw [hsub, dotProduct_zero, Complex.zero_im]
  rw [im_star_dotProduct_shifted_resolvent hHerm v δ (x - y)] at him0
  have hsum0 : ∑ i : Fin n, ‖(x - y) i‖ ^ 2 = 0 := by nlinarith
  have hall0 : ∀ i ∈ Finset.univ, ‖(x - y) i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsum0
  ext i
  have hnorm0 : ‖(x - y) i‖ = 0 := sq_eq_zero_iff.mp (hall0 i (Finset.mem_univ i))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

lemma isSymm_nonsing_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hSymm : A.IsSymm) :
    A⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSymm.eq]

theorem ward_identity_im {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hSymm : H.IsSymm) (hHerm : H.IsHermitian) (v : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) (o : Fin n) :
    let A := H + Matrix.diagonal (fun i => (v i : ℂ)) +
      ((δ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ);
    -(A⁻¹ o o).im = δ * ∑ j : Fin n, ‖A⁻¹ o j‖ ^ 2 := by
  intro A
  have hUnit : IsUnit A := isUnit_shifted_resolvent hHerm v hδ
  have hDet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hUnit
  have hASymm : A.IsSymm := by
    dsimp [A]
    exact (hSymm.add (Matrix.isSymm_diagonal _)).add (Matrix.isSymm_one.smul _)
  have hInvSymm : A⁻¹.IsSymm := isSymm_nonsing_inv hASymm
  set z : Fin n → ℂ := A⁻¹.mulVec (Pi.single o 1)
  have hAz : A.mulVec z = Pi.single o 1 := by
    dsimp [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDet, Matrix.one_mulVec]
  have hz_apply : ∀ j : Fin n, z j = A⁻¹ o j := by
    intro j
    dsimp [z]
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_boole, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact congr_fun (congr_fun hInvSymm o) j
  have him1 : (star z ⬝ᵥ A.mulVec z).im = -(A⁻¹ o o).im := by
    rw [hAz, dotProduct_single, mul_one, Pi.star_apply, hz_apply o, RCLike.star_def,
      Complex.conj_im]
  have him2 : (star z ⬝ᵥ A.mulVec z).im = δ * ∑ j : Fin n, ‖A⁻¹ o j‖ ^ 2 := by
    rw [im_star_dotProduct_shifted_resolvent hHerm v δ z]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz_apply j]
  exact him1.symm.trans him2

theorem conductance_isSymm {n : ℕ} (G : SimpleGraph (Fin n)) (E disorder ε : ℝ) :
    (OMA.S_arxiv_2611_27863.conductance (OMA.S_arxiv_2611_27863.energyMatrix G E disorder) ε).IsSymm := by
  set H := OMA.S_arxiv_2611_27863.energyMatrix G E disorder
  set A := H + (((1 + ε) / Real.sqrt 2 : ℝ) : ℂ) • Complex.I • (1 : OMA.S_arxiv_2611_27863.ComplexMatrix n)
  have hASymm : A.IsSymm :=
    (energyMatrix_isSymm G E disorder).add ((Matrix.isSymm_one.smul _).smul _)
  have hInvSymm : A⁻¹.IsSymm := isSymm_nonsing_inv hASymm
  ext i j
  rw [Matrix.transpose_apply, conductance_apply, conductance_apply]
  have hij : A⁻¹ j i = A⁻¹ i j := congr_fun (congr_fun hInvSymm i) j
  rw [hij]

theorem conductance_diag_pos {n : ℕ} (G : SimpleGraph (Fin n)) (E disorder : ℝ)
    {ε : ℝ} (hε : 0 < ε) (o : Fin n) :
    0 < OMA.S_arxiv_2611_27863.conductance (OMA.S_arxiv_2611_27863.energyMatrix G E disorder) ε o o := by
  set H := OMA.S_arxiv_2611_27863.energyMatrix G E disorder
  rw [conductance_apply]
  set δ : ℝ := (1 + ε) / Real.sqrt 2
  have hδ : 0 < δ := by positivity
  set A := H + ((δ : ℝ) : ℂ) • Complex.I • (1 : OMA.S_arxiv_2611_27863.ComplexMatrix n)
  have hAeq : A = H + Matrix.diagonal (fun _ : Fin n => ((0 : ℝ) : ℂ)) +
      ((δ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    simp [A, smul_smul]
  have hUnit : IsUnit A := by
    rw [hAeq]
    exact isUnit_shifted_resolvent (energyMatrix_isHermitian G E disorder) (fun _ => 0) hδ
  by_contra hle
  have hzero : ‖A⁻¹ o o‖ ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
  have haoo : A⁻¹ o o = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  have hward := ward_identity_im (energyMatrix_isSymm G E disorder)
    (energyMatrix_isHermitian G E disorder) (fun _ => 0) hδ o
  dsimp only at hward
  rw [← hAeq, haoo, Complex.zero_im, neg_zero] at hward
  have hsum0 : ∑ j : Fin n, ‖A⁻¹ o j‖ ^ 2 = 0 := by nlinarith
  have hall0 : ∀ j ∈ Finset.univ, ‖A⁻¹ o j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum0
  have hrow0 : ∀ j : Fin n, A⁻¹ o j = 0 := fun j =>
    norm_eq_zero.mp (sq_eq_zero_iff.mp (hall0 j (Finset.mem_univ j)))
  have hmul : (A⁻¹ * A) o o = 1 := by
    rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hUnit), Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hmul
  simp [hrow0] at hmul

theorem pinning_pos {n : ℕ} (G : SimpleGraph (Fin n)) (E disorder : ℝ)
    {ε : ℝ} (hε : 0 < ε) (o : Fin n) :
    0 < OMA.S_arxiv_2611_27863.pinning
      (OMA.S_arxiv_2611_27863.conductance (OMA.S_arxiv_2611_27863.energyMatrix G E disorder) ε) ε o := by
  set W := OMA.S_arxiv_2611_27863.conductance (OMA.S_arxiv_2611_27863.energyMatrix G E disorder) ε
  rw [pinning_apply]
  have hdiag : 0 < W o o := conductance_diag_pos G E disorder hε o
  have hle : W o o ≤ ∑ j : Fin n, W o j :=
    Finset.single_le_sum (fun j _ => conductance_nonneg _ ε o j) (Finset.mem_univ o)
  exact mul_pos hε (lt_of_lt_of_le hdiag hle)

/-! ### Pillar 3: Graph-Automorphism Equivariance and Origin Elimination -/

lemma lapMatrix_submatrix_iso {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (e : G ≃g G) :
    (G.lapMatrix ℂ).submatrix e e = G.lapMatrix ℂ := by
  ext i j
  simp only [Matrix.submatrix_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
    e.injective.eq_iff, e.map_rel_iff]
  have hdeg : (G.degree (e i) : ℂ) = (G.degree i : ℂ) := by
    rw [SimpleGraph.degree_eq_sum_if_adj, SimpleGraph.degree_eq_sum_if_adj]
    rw [← Equiv.sum_comp e.toEquiv (fun k => if G.Adj (e i) k then (1 : ℂ) else 0)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [RelIso.coe_fn_toEquiv, e.map_rel_iff]
  rw [hdeg]

lemma energyMatrix_submatrix_iso {n : ℕ} {G : SimpleGraph (Fin n)} (E disorder : ℝ)
    (e : G ≃g G) :
    (OMA.S_arxiv_2611_27863.energyMatrix G E disorder).submatrix e e =
      OMA.S_arxiv_2611_27863.energyMatrix G E disorder := by
  classical
  unfold OMA.S_arxiv_2611_27863.energyMatrix
  ext i j
  have hlap := congr_fun (congr_fun (lapMatrix_submatrix_iso e) i) j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, e.injective.eq_iff] at hlap ⊢
  rw [hlap]

theorem conductance_apply_iso {n : ℕ} {G : SimpleGraph (Fin n)} (E disorder ε : ℝ)
    (e : G ≃g G) (i j : Fin n) :
    let H := OMA.S_arxiv_2611_27863.energyMatrix G E disorder;
    OMA.S_arxiv_2611_27863.conductance H ε (e i) (e j) =
      OMA.S_arxiv_2611_27863.conductance H ε i j := by
  intro H
  rw [conductance_apply, conductance_apply]
  set A := H + (((1 + ε) / Real.sqrt 2 : ℝ) : ℂ) • Complex.I • (1 : OMA.S_arxiv_2611_27863.ComplexMatrix n)
  have hAsub : A.submatrix e.toEquiv e.toEquiv = A := by
    ext a b
    have hH := congr_fun (congr_fun (energyMatrix_submatrix_iso E disorder e) a) b
    simp only [A, H, Matrix.submatrix_apply, RelIso.coe_fn_toEquiv, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, e.injective.eq_iff] at hH ⊢
    rw [hH]
  have hInv : A⁻¹.submatrix e.toEquiv e.toEquiv = A⁻¹ := by
    rw [← Matrix.inv_submatrix_equiv A e.toEquiv e.toEquiv, hAsub]
  have hij : A⁻¹ (e i) (e j) = A⁻¹ i j := congr_fun (congr_fun hInv i) j
  rw [hij]

theorem pinning_apply_iso {n : ℕ} {G : SimpleGraph (Fin n)} (E disorder ε : ℝ)
    (e : G ≃g G) (i : Fin n) :
    let H := OMA.S_arxiv_2611_27863.energyMatrix G E disorder;
    let W := OMA.S_arxiv_2611_27863.conductance H ε;
    OMA.S_arxiv_2611_27863.pinning W ε (e i) = OMA.S_arxiv_2611_27863.pinning W ε i := by
  intro H W
  rw [pinning_apply, pinning_apply]
  congr 1
  rw [← Equiv.sum_comp e.toEquiv (fun j => W (e i) j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact conductance_apply_iso E disorder ε e i j

theorem pinning_const {n : ℕ} {G : SimpleGraph (Fin n)}
    (htrans : ∀ i j : Fin n, ∃ e : G ≃g G, e i = j)
    (E disorder ε : ℝ) (i j : Fin n) :
    let H := OMA.S_arxiv_2611_27863.energyMatrix G E disorder;
    let W := OMA.S_arxiv_2611_27863.conductance H ε;
    OMA.S_arxiv_2611_27863.pinning W ε i = OMA.S_arxiv_2611_27863.pinning W ε j := by
  intro H W
  obtain ⟨e, rfl⟩ := htrans i j
  exact (pinning_apply_iso E disorder ε e i).symm

theorem andersonMoment_eq_of_iso {n : ℕ} {G : SimpleGraph (Fin n)} (E disorder ε p : ℝ)
    (e : G ≃g G) (o : Fin n) :
    let H := OMA.S_arxiv_2611_27863.energyMatrix G E disorder;
    OMA.S_arxiv_2611_27863.andersonMoment H ε p (e o) =
      OMA.S_arxiv_2611_27863.andersonMoment H ε p o := by
  intro H
  unfold OMA.S_arxiv_2611_27863.andersonMoment
  set μ := ProbabilityTheory.cauchyMeasure 0 (Real.toNNReal (1 / Real.sqrt 2))
  set Φ : OMA.S_arxiv_2611_27863.Sites n ≃ᵐ OMA.S_arxiv_2611_27863.Sites n :=
    MeasurableEquiv.arrowCongr' e.toEquiv.symm (MeasurableEquiv.refl ℝ)
  have hΦ_apply : ∀ (v : OMA.S_arxiv_2611_27863.Sites n) (i : Fin n), Φ v i = v (e i) := by
    intro v i
    change (MeasurableEquiv.refl ℝ) (v (e.toEquiv.symm.symm i)) = v (e i)
    rfl
  have hmp : MeasurePreserving Φ
      (Measure.pi (fun _ : Fin n => μ)) (Measure.pi (fun _ : Fin n => μ)) :=
    MeasureTheory.measurePreserving_arrowCongr' (μ := fun _ => μ) (ν := fun _ => μ)
      e.toEquiv.symm (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id μ)
  change (∫ v : OMA.S_arxiv_2611_27863.Sites n,
      (let A := H + Matrix.diagonal (fun i => (v i : ℂ)) +
        (((ε / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) • (1 : OMA.S_arxiv_2611_27863.ComplexMatrix n)
       |Real.sqrt 2 * (A⁻¹ (e o) (e o)).im| ^ p) ∂Measure.pi (fun _ => μ)) =
    ∫ v : OMA.S_arxiv_2611_27863.Sites n,
      (let A := H + Matrix.diagonal (fun i => (v i : ℂ)) +
        (((ε / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) • (1 : OMA.S_arxiv_2611_27863.ComplexMatrix n)
       |Real.sqrt 2 * (A⁻¹ o o).im| ^ p) ∂Measure.pi (fun _ => μ)
  conv_rhs => rw [← hmp.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  set A_v := H + Matrix.diagonal (fun i => (v i : ℂ)) +
    (((ε / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) • (1 : OMA.S_arxiv_2611_27863.ComplexMatrix n)
  set A_Φ := H + Matrix.diagonal (fun i => (Φ v i : ℂ)) +
    (((ε / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) • (1 : OMA.S_arxiv_2611_27863.ComplexMatrix n)
  change |Real.sqrt 2 * (A_v⁻¹ (e o) (e o)).im| ^ p = |Real.sqrt 2 * (A_Φ⁻¹ o o).im| ^ p
  have hsub : A_v.submatrix e.toEquiv e.toEquiv = A_Φ := by
    ext i j
    have hH := congr_fun (congr_fun (energyMatrix_submatrix_iso E disorder e) i) j
    simp only [A_v, A_Φ, H, Matrix.submatrix_apply, RelIso.coe_fn_toEquiv, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, e.injective.eq_iff, hΦ_apply] at hH ⊢
    rw [hH]
  have hinv : A_Φ⁻¹ o o = A_v⁻¹ (e o) (e o) := by
    rw [← hsub, Matrix.inv_submatrix_equiv]
    rfl
  rw [hinv]

theorem sigmaMoment_eq_of_iso {n : ℕ} {G : SimpleGraph (Fin n)} (E disorder ε r p : ℝ)
    (e : G ≃g G) (o : Fin n) :
    let H := OMA.S_arxiv_2611_27863.energyMatrix G E disorder;
    let W := OMA.S_arxiv_2611_27863.conductance H ε;
    let η := OMA.S_arxiv_2611_27863.pinning W ε;
    OMA.S_arxiv_2611_27863.sigmaMoment W η r p (e o) =
      OMA.S_arxiv_2611_27863.sigmaMoment W η r p o := by
  intro H W η
  unfold OMA.S_arxiv_2611_27863.sigmaMoment
  dsimp only
  set cone : Set (OMA.S_arxiv_2611_27863.Sites n) :=
    {β | (OMA.S_arxiv_2611_27863.betaMatrix W r β).PosDef}
  set b : OMA.S_arxiv_2611_27863.Sites n := fun i => r * η i
  set density : OMA.S_arxiv_2611_27863.Sites n → ℝ :=
    fun β => OMA.S_arxiv_2611_27863.betaWeight (OMA.S_arxiv_2611_27863.betaMatrix W r β) b
  set Φ : OMA.S_arxiv_2611_27863.Sites n ≃ᵐ OMA.S_arxiv_2611_27863.Sites n :=
    MeasurableEquiv.arrowCongr' e.toEquiv.symm (MeasurableEquiv.refl ℝ)
  have hΦ_apply : ∀ (β : OMA.S_arxiv_2611_27863.Sites n) (i : Fin n), Φ β i = β (e i) := by
    intro β i
    change (MeasurableEquiv.refl ℝ) (β (e.toEquiv.symm.symm i)) = β (e i)
    rfl
  have hmp : MeasurePreserving Φ volume volume :=
    MeasureTheory.volume_preserving_arrowCongr' e.toEquiv.symm (MeasurableEquiv.refl ℝ)
      (MeasurePreserving.id volume)
  have hW_iso : ∀ i j : Fin n, W (e i) (e j) = W i j :=
    conductance_apply_iso E disorder ε e
  have hη_iso : ∀ i : Fin n, η (e i) = η i :=
    pinning_apply_iso E disorder ε e
  have hb_iso : ∀ i : Fin n, b (e i) = b i := fun i => by dsimp [b]; rw [hη_iso i]
  have hM_sub : ∀ β : OMA.S_arxiv_2611_27863.Sites n,
      (OMA.S_arxiv_2611_27863.betaMatrix W r β).submatrix e.toEquiv e.toEquiv =
        OMA.S_arxiv_2611_27863.betaMatrix W r (Φ β) := by
    intro β
    ext i j
    simp only [OMA.S_arxiv_2611_27863.betaMatrix, Matrix.submatrix_apply, RelIso.coe_fn_toEquiv,
      Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, e.injective.eq_iff,
      hΦ_apply, hW_iso]
  have hcone_pre : Φ ⁻¹' cone = cone := by
    ext β
    simp only [mem_preimage, cone, Set.mem_ofPred, ← hM_sub β]
    refine ⟨fun h => ?_, fun h => h.submatrix e.injective⟩
    have hback := h.submatrix e.symm.injective
    convert hback using 1
    ext i j
    simp
  have hpsi_iso : ∀ β : OMA.S_arxiv_2611_27863.Sites n, ∀ i : Fin n,
      ((OMA.S_arxiv_2611_27863.betaMatrix W r (Φ β))⁻¹.mulVec b) i =
        ((OMA.S_arxiv_2611_27863.betaMatrix W r β)⁻¹.mulVec b) (e i) := by
    intro β i
    rw [← hM_sub β, Matrix.inv_submatrix_equiv]
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, RelIso.coe_fn_toEquiv]
    rw [← Equiv.sum_comp e.toEquiv
      (fun j => (OMA.S_arxiv_2611_27863.betaMatrix W r β)⁻¹ (e i) j * b j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hb_iso j]
  have hdens_iso : ∀ β : OMA.S_arxiv_2611_27863.Sites n, density (Φ β) = density β := by
    intro β
    dsimp [density]
    unfold OMA.S_arxiv_2611_27863.betaWeight
    have hdet : (OMA.S_arxiv_2611_27863.betaMatrix W r (Φ β)).det =
        (OMA.S_arxiv_2611_27863.betaMatrix W r β).det := by
      rw [← hM_sub β, Matrix.det_submatrix_equiv_self]
    have hsumA : (∑ i : Fin n, ∑ j : Fin n, OMA.S_arxiv_2611_27863.betaMatrix W r (Φ β) i j) =
        ∑ i : Fin n, ∑ j : Fin n, OMA.S_arxiv_2611_27863.betaMatrix W r β i j := by
      conv_rhs =>
        rw [← Equiv.sum_comp e.toEquiv
          (fun i => ∑ j : Fin n, OMA.S_arxiv_2611_27863.betaMatrix W r β i j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [RelIso.coe_fn_toEquiv]
      conv_rhs =>
        rw [← Equiv.sum_comp e.toEquiv
          (fun j => OMA.S_arxiv_2611_27863.betaMatrix W r β (e i) j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := congr_fun (congr_fun (hM_sub β) i) j
      simpa using this.symm
    have hquad : (∑ i : Fin n, b i * ((OMA.S_arxiv_2611_27863.betaMatrix W r (Φ β))⁻¹.mulVec b) i) =
        ∑ i : Fin n, b i * ((OMA.S_arxiv_2611_27863.betaMatrix W r β)⁻¹.mulVec b) i := by
      conv_rhs =>
        rw [← Equiv.sum_comp e.toEquiv
          (fun i => b i * ((OMA.S_arxiv_2611_27863.betaMatrix W r β)⁻¹.mulVec b) i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [RelIso.coe_fn_toEquiv, hb_iso i, hpsi_iso β i]
    rw [hdet, hsumA, hquad]
  have hWpsi_iso : ∀ β : OMA.S_arxiv_2611_27863.Sites n,
      (W.mulVec ((OMA.S_arxiv_2611_27863.betaMatrix W r (Φ β))⁻¹.mulVec b)) o =
        (W.mulVec ((OMA.S_arxiv_2611_27863.betaMatrix W r β)⁻¹.mulVec b)) (e o) := by
    intro β
    set ψΦ := (OMA.S_arxiv_2611_27863.betaMatrix W r (Φ β))⁻¹.mulVec b
    set ψβ := (OMA.S_arxiv_2611_27863.betaMatrix W r β)⁻¹.mulVec b
    change ∑ j : Fin n, W o j * ψΦ j = ∑ j : Fin n, W (e o) j * ψβ j
    conv_rhs =>
      rw [← Equiv.sum_comp e.toEquiv (fun j => W (e o) j * ψβ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [RelIso.coe_fn_toEquiv, hW_iso o j]
    rw [show ψΦ j = ψβ (e j) from hpsi_iso β j]
  have hnum :
      (∫ β in cone,
          (η (e o) + (W.mulVec ((OMA.S_arxiv_2611_27863.betaMatrix W r β)⁻¹.mulVec b)) (e o)) ^ p *
            density β) =
        ∫ β in cone,
          (η o + (W.mulVec ((OMA.S_arxiv_2611_27863.betaMatrix W r β)⁻¹.mulVec b)) o) ^ p *
            density β := by
    have hpre := hmp.setIntegral_preimage_emb Φ.measurableEmbedding
      (fun β => (η o + (W.mulVec ((OMA.S_arxiv_2611_27863.betaMatrix W r β)⁻¹.mulVec b)) o) ^ p *
        density β) cone
    rw [hcone_pre] at hpre
    rw [← hpre]
    congr 1
    ext β
    rw [hη_iso o, hWpsi_iso β, hdens_iso β]
  rw [hnum]

/-! ### Pillar 4: Exact Scalar Reduction of the `n = 1` Base Case -/

lemma matrix_inv_fin_one_apply {𝕜 : Type*} [Field 𝕜] (M : Matrix (Fin 1) (Fin 1) 𝕜) :
    M⁻¹ 0 0 = (M 0 0)⁻¹ := by
  rw [Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one]
  simp [Ring.inverse_eq_inv']

lemma posDef_fin_one_iff (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M.PosDef ↔ 0 < M 0 0 := by
  have hdiag : M = Matrix.diagonal (fun _ : Fin 1 => M 0 0) := by
    ext i j
    rw [Unique.eq_default i, Unique.eq_default j]
    simp
  rw [hdiag, Matrix.posDef_diagonal_iff]
  exact ⟨fun h => h 0, fun h _ => h⟩

lemma energyMatrix_fin_one_apply (G : SimpleGraph (Fin 1)) (E disorder : ℝ) :
    OMA.S_arxiv_2611_27863.energyMatrix G E disorder 0 0 = ((-E / disorder : ℝ) : ℂ) := by
  classical
  have hno_adj : ¬ G.Adj 0 0 := G.loopless.irrefl 0
  have hdeg : G.degree 0 = 0 := by
    have h := SimpleGraph.degree_eq_sum_if_adj (R := ℕ) G 0
    rw [Fin.sum_univ_one, if_neg hno_adj] at h
    exact_mod_cast h
  have hlap : (G.lapMatrix ℂ) 0 0 = 0 := by
    change (G.degMatrix ℂ - G.adjMatrix ℂ) 0 0 = 0
    rw [Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply_eq, hdeg, Nat.cast_zero,
      SimpleGraph.adjMatrix_apply, if_neg hno_adj, sub_self]
  change ((disorder : ℂ)⁻¹) * ((G.lapMatrix ℂ) 0 0 - (E : ℂ) * (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) =
    ((-E / disorder : ℝ) : ℂ)
  rw [hlap, Matrix.one_apply_eq]
  push_cast
  ring

lemma conductance_fin_one_apply (G : SimpleGraph (Fin 1)) (E disorder ε : ℝ) :
    OMA.S_arxiv_2611_27863.conductance
      (OMA.S_arxiv_2611_27863.energyMatrix G E disorder) ε 0 0 =
      ((-E / disorder) ^ 2 + (1 + ε) ^ 2 / 2)⁻¹ := by
  rw [conductance_apply]
  set A := OMA.S_arxiv_2611_27863.energyMatrix G E disorder +
    (((1 + ε) / Real.sqrt 2 : ℝ) : ℂ) • Complex.I • (1 : OMA.S_arxiv_2611_27863.ComplexMatrix 1)
  rw [matrix_inv_fin_one_apply A, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq]
  have hA00 : A 0 0 = ((-E / disorder : ℝ) : ℂ) + (((1 + ε) / Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
    change OMA.S_arxiv_2611_27863.energyMatrix G E disorder 0 0 +
      (((1 + ε) / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) = _
    rw [energyMatrix_fin_one_apply, Matrix.one_apply_eq, mul_one]
  rw [hA00, Complex.normSq_add_mul_I, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma pinning_fin_one_apply (G : SimpleGraph (Fin 1)) (E disorder ε : ℝ) :
    let H := OMA.S_arxiv_2611_27863.energyMatrix G E disorder;
    let W := OMA.S_arxiv_2611_27863.conductance H ε;
    OMA.S_arxiv_2611_27863.pinning W ε 0 =
      ε * ((-E / disorder) ^ 2 + (1 + ε) ^ 2 / 2)⁻¹ := by
  intro H W
  rw [pinning_apply, Fin.sum_univ_one]
  dsimp [W, H]
  rw [conductance_fin_one_apply]

theorem andersonMoment_fin_one_eq (G : SimpleGraph (Fin 1)) (E disorder : ℝ)
    {ε : ℝ} (hε : 0 < ε) (p : ℝ) :
    let H := OMA.S_arxiv_2611_27863.energyMatrix G E disorder;
    let μ := ProbabilityTheory.cauchyMeasure 0 (Real.toNNReal (1 / Real.sqrt 2));
    OMA.S_arxiv_2611_27863.andersonMoment H ε p 0 =
      ∫ v : ℝ, (ε / ((-E / disorder + v) ^ 2 + ε ^ 2 / 2)) ^ p ∂μ := by
  intro H μ
  unfold OMA.S_arxiv_2611_27863.andersonMoment
  have hmp := MeasureTheory.measurePreserving_funUnique μ (Fin 1)
  set e1 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  set F : (Fin 1 → ℝ) → ℝ := fun s =>
    let A := H + Matrix.diagonal (fun i => (s i : ℂ)) +
      (((ε / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) • (1 : OMA.S_arxiv_2611_27863.ComplexMatrix 1)
    |Real.sqrt 2 * (A⁻¹ 0 0).im| ^ p
  change (∫ s : Fin 1 → ℝ, F s ∂Measure.pi (fun _ => μ)) =
    ∫ v : ℝ, (ε / ((-E / disorder + v) ^ 2 + ε ^ 2 / 2)) ^ p ∂μ
  have hcongr_lhs : (∫ s : Fin 1 → ℝ, F s ∂Measure.pi (fun _ => μ)) =
      ∫ s : Fin 1 → ℝ, F (e1.symm (e1 s)) ∂Measure.pi (fun _ => μ) :=
    integral_congr_ae (ae_of_all _ fun s => congr_arg F (e1.symm_apply_apply s).symm)
  refine hcongr_lhs.trans ((hmp.integral_comp' (fun v : ℝ => F (e1.symm v))).trans ?_)
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  set A := H + Matrix.diagonal (fun i : Fin 1 => (e1.symm v i : ℂ)) +
    (((ε / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) • (1 : OMA.S_arxiv_2611_27863.ComplexMatrix 1)
  change |Real.sqrt 2 * (A⁻¹ 0 0).im| ^ p = (ε / ((-E / disorder + v) ^ 2 + ε ^ 2 / 2)) ^ p
  have he1 : e1.symm v 0 = v := rfl
  have hA00 : A 0 0 = ((-E / disorder + v : ℝ) : ℂ) + ((ε / Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
    simp only [A, H, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, energyMatrix_fin_one_apply, he1, smul_eq_mul, mul_one]
    push_cast
    ring
  rw [matrix_inv_fin_one_apply A, hA00, Complex.inv_im, Complex.normSq_add_mul_I]
  have him : (((-E / disorder + v : ℝ) : ℂ) + ((ε / Real.sqrt 2 : ℝ) : ℂ) * Complex.I).im =
      ε / Real.sqrt 2 := by simp
  rw [him, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hinside :
      Real.sqrt 2 * (-(ε / Real.sqrt 2) / ((-E / disorder + v) ^ 2 + ε ^ 2 / 2)) =
        -(ε / ((-E / disorder + v) ^ 2 + ε ^ 2 / 2)) := by
    field_simp [hsq2]
  rw [hinside, abs_neg, abs_of_pos (by positivity)]

theorem sigmaMoment_fin_one_eq (G : SimpleGraph (Fin 1)) (E disorder : ℝ)
    {ε q : ℝ} (_hε : 0 < ε) (_hq : 0 < q) (p : ℝ) :
    let H := OMA.S_arxiv_2611_27863.energyMatrix G E disorder;
    let W := OMA.S_arxiv_2611_27863.conductance H ε;
    let η := OMA.S_arxiv_2611_27863.pinning W ε;
    let w : ℝ := ((-E / disorder) ^ 2 + (1 + ε) ^ 2 / 2)⁻¹;
    let dens : ℝ → ℝ := fun x =>
      Real.exp (-x / 2 - (q * ε * w) ^ 2 / (2 * x) + q * ε * w) / Real.sqrt x;
    OMA.S_arxiv_2611_27863.sigmaMoment W η q p 0 =
      (∫ x in Ioi (0 : ℝ), (ε * w + w * (q * ε * w / x)) ^ p * dens x) /
        (∫ x in Ioi (0 : ℝ), dens x) := by
  intro H W η w dens
  unfold OMA.S_arxiv_2611_27863.sigmaMoment
  dsimp only
  have hW00 : W 0 0 = w := conductance_fin_one_apply G E disorder ε
  have hη0 : η 0 = ε * w := pinning_fin_one_apply G E disorder ε
  set cone : Set (OMA.S_arxiv_2611_27863.Sites 1) :=
    {β | (OMA.S_arxiv_2611_27863.betaMatrix W q β).PosDef}
  set b : OMA.S_arxiv_2611_27863.Sites 1 := fun i => q * η i
  set density : OMA.S_arxiv_2611_27863.Sites 1 → ℝ :=
    fun β => OMA.S_arxiv_2611_27863.betaWeight (OMA.S_arxiv_2611_27863.betaMatrix W q β) b
  set e1 : OMA.S_arxiv_2611_27863.Sites 1 ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e1 volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hcone_eq : cone = e1 ⁻¹' Ioi (q * w) := by
    ext β
    simp only [cone, Set.mem_ofPred, mem_preimage, mem_Ioi]
    rw [posDef_fin_one_iff]
    simp only [OMA.S_arxiv_2611_27863.betaMatrix, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      Matrix.smul_apply, smul_eq_mul, hW00, sub_pos]
    rfl
  have hshift : ∀ f : ℝ → ℝ, (∫ y in Ioi (q * w), f y) = ∫ x in Ioi (0 : ℝ), f (x + q * w) := by
    intro f
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_add_right_eq_self _ (q * w)]
    congr 1
    ext x
    simp only [Set.indicator_apply, mem_Ioi]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; linarith
    · exfalso; linarith
    · rfl
  have hd_eval : ∀ x : ℝ, 0 < x → density (e1.symm (x + q * w)) = dens x := by
    intro x hx
    dsimp [density, dens]
    unfold OMA.S_arxiv_2611_27863.betaWeight
    set M := OMA.S_arxiv_2611_27863.betaMatrix W q (e1.symm (x + q * w))
    have hM00 : M 0 0 = x := by
      change (x + q * w) - q * W 0 0 = x
      rw [hW00]
      ring
    have hb0 : b 0 = q * ε * w := by
      dsimp [b]
      rw [hη0]
      ring
    rw [Matrix.det_fin_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, matrix_inv_fin_one_apply M, hM00, hb0]
    congr 2
    field_simp [hx.ne']
  have hpre_int : ∀ F : OMA.S_arxiv_2611_27863.Sites 1 → ℝ,
      (∫ β in cone, F β) = ∫ y in Ioi (q * w), F (e1.symm y) := by
    intro F
    have hF : F = fun β => F (e1.symm (e1 β)) := by
      ext β
      rw [e1.symm_apply_apply]
    conv_lhs => rw [hcone_eq, hF]
    exact hmp.setIntegral_preimage_emb e1.measurableEmbedding
      (fun y => F (e1.symm y)) (Ioi (q * w))
  have hnum_eq :
      (∫ β in cone,
          (η 0 + (W.mulVec ((OMA.S_arxiv_2611_27863.betaMatrix W q β)⁻¹.mulVec b)) 0) ^ p *
            density β) =
        ∫ x in Ioi (0 : ℝ), (ε * w + w * (q * ε * w / x)) ^ p * dens x := by
    rw [hpre_int, hshift]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx' : 0 < x := mem_Ioi.mp hx
    rw [hd_eval x hx', hη0]
    congr 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hW00]
    set M := OMA.S_arxiv_2611_27863.betaMatrix W q (e1.symm (x + q * w))
    have hM00 : M 0 0 = x := by
      change (x + q * w) - q * W 0 0 = x
      rw [hW00]
      ring
    have hb0 : b 0 = q * ε * w := by dsimp [b]; rw [hη0]; ring
    rw [matrix_inv_fin_one_apply M, hM00, hb0]
    ring
  have hden_eq : (∫ β in cone, density β) = ∫ x in Ioi (0 : ℝ), dens x := by
    rw [hpre_int, hshift]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => hd_eval x (mem_Ioi.mp hx)
  rw [hnum_eq, hden_eq]

/-! ### Main Reduction Assembly -/

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2611_27863.main := by
  intro h1 h2 h3 p hp₀ hp₁
  obtain ⟨r, ⟨hr_pos, hr_eq⟩, _⟩ := exists_unique_calibration hp₀ hp₁
  have hr_lt_one : r < 1 := calibration_lt_one hp₀ hp₁ hr_pos hr_eq
  refine ⟨r, hr_pos, hr_lt_one, hr_eq, ?_⟩
  intro n G hconn htrans E disorder ε hdis hε o
  match n with
  | 0 => exact Fin.elim0 o
  | 1 =>
    have ho : o = 0 := Subsingleton.elim o 0
    subst ho
    have ha := andersonMoment_fin_one_eq G E disorder hε p
    have hsr := sigmaMoment_fin_one_eq G E disorder hε hr_pos p
    have hs1 := sigmaMoment_fin_one_eq G E disorder hε zero_lt_one p
    dsimp only
    rw [ha, hsr, hs1]
    have hstep := h1 p r (-E / disorder) ε hp₀ hp₁ hr_pos hr_lt_one hr_eq hε
    convert hstep using 4
    ring_nf
  | m + 2 =>
    obtain ⟨e, he⟩ := htrans 0 o
    dsimp only
    rw [← he,
      sigmaMoment_eq_of_iso E disorder ε r p e 0,
      andersonMoment_eq_of_iso E disorder ε p e 0,
      sigmaMoment_eq_of_iso E disorder ε 1 p e 0]
    exact ⟨h2 p r hp₀ hp₁ hr_pos hr_lt_one hr_eq m G hconn htrans E disorder ε hdis hε,
      h3 p hp₀ hp₁ m G hconn htrans E disorder ε hdis hε⟩

end OMA.R_arxiv_2611_27863_R1
