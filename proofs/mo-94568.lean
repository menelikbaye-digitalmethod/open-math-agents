import OMAStatements.S_mo_94568
import Mathlib

/-!
Proof of the Erdős–Yau estimate asked about in MathOverflow question 94568
(statement `OMA.S_mo_94568.main`).

Write `d = k + 2`, `φ(x) = 1 / √(x² + ε²) = 1 / |x + iε|` and `g(y) = (1 + |y|²)^(-d)`, so
the integrand is `φ(α - |w|²) g(w - z)`. Fix `c₀ = 1 / d`.

1. Pointwise splitting. If `|w| < 1` then `g ≤ 1` and the integrand is at most
   `1_{|w|<1} φ(α - |w|²)`. If `|w| ≥ 1`, pick a coordinate `i` with `wᵢ²` maximal; then
   `|w|² ≤ d wᵢ²`, so `wᵢ² ≥ 1/d ≥ c₀²`. Writing `t = wᵢ` and `y` for the other `d - 1`
   coordinates, `|w|² = t² + |y|²` and `g(w - z) ≤ (1 + |y - y_z|²)^(-d) =: G(y - y_z)`. So the
   integrand is at most `1_{t² ≥ c₀²} φ((α - |y|²) - t²) G(y - y_z)`, summed over the `d`
   choices of `i`.
2. Ball part. By the polar formula for radial functions (`integral_fun_norm_addHaar`) the
   integral of `1_{|w|<1} φ(α - |w|²)` is `d |B₁| ∫₀¹ r^(d-1) φ(α - r²) dr`, and
   `r^(d-1) ≤ r` there (`d ≥ 2`). The derivative of `arsinh((r² - α)/ε)` is `2r φ(α - r²)`,
   so for `-1 < α < 2` the integral is at most `arsinh(2/ε) ≤ log(1 + 4/ε) ≤ 4 + |log ε|`;
   otherwise `|α - r²| ≥ 1` on `(0, 1)` and the integrand is at most 1.
3. Slice part. Each slice term is the pullback of a function on `ℝ × ℝ^(d-1)` under the
   measure-preserving coordinate map. By Tonelli (integrate in `t` first) and translation
   invariance it is at most `J · ∫ G`, where `∫ G < ∞` (bounded by a multiple of
   `∫ (1 + |y|)^(-2d)`, finite since `2d > d - 1`) and `J` bounds, uniformly in `β`,
   `∫_{t² ≥ c₀²} φ(β - t²) dt`.
4. The bound on `J`. By symmetry it suffices to take `t ≥ c₀`. Where `|t² - β| ≥ t²/2`,
   `φ(β - t²) ≤ 2/t²`, with integral `2/c₀`. The remaining set is nonempty only if
   `β > c₀²/2`, and it lies in `[m, M]` with `m = √(2β/3)`, `M = √(2β)`; there
   `φ ≤ (t/m) φ`, and by the same antiderivative the integral is at most
   `arsinh(β/ε)/m ≤ (2√(1 + 2β) + |log ε|)/m`, which is bounded by a constant times
   `1 + |log ε|` because `m ≥ c₀/√3` and `(1 + 2β)/m²` is bounded.
5. Altogether the integral is at most `C' (1 + |log ε|)`, and `1 ≤ |log ε| / log 2` for
   `ε ≤ 1/2`, which gives `C |log ε|`.
-/

open MeasureTheory Set Real

namespace MO94568

noncomputable def φ (ε x : ℝ) : ℝ := 1 / √(x ^ 2 + ε ^ 2)

lemma φ_nonneg (ε x : ℝ) : 0 ≤ φ ε x := by unfold φ; positivity

lemma φ_le_inv_abs (ε x : ℝ) (hx : x ≠ 0) : φ ε x ≤ 1 / |x| := by
  unfold φ
  apply one_div_le_one_div_of_le (abs_pos.2 hx)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith)

lemma φ_le_inv_eps {ε : ℝ} (hε : 0 < ε) (x : ℝ) : φ ε x ≤ 1 / ε := by
  unfold φ
  apply one_div_le_one_div_of_le hε
  rw [Real.le_sqrt hε.le (by positivity)]
  nlinarith [sq_nonneg x]

lemma φ_neg_sq (ε β t : ℝ) : φ ε (β - (-t) ^ 2) = φ ε (β - t ^ 2) := by ring_nf

lemma continuous_φ {ε : ℝ} (hε : 0 < ε) : Continuous (φ ε) := by
  unfold φ
  refine Continuous.div continuous_const (by fun_prop) fun x => ?_
  have : 0 < x ^ 2 + ε ^ 2 := by positivity
  exact (Real.sqrt_pos.2 this).ne'

noncomputable def Gf (ε β t : ℝ) : ℝ := Real.arsinh ((t ^ 2 - β) / ε)

lemma hasDerivAt_Gf {ε : ℝ} (hε : 0 < ε) (β t : ℝ) :
    HasDerivAt (Gf ε β) (2 * t * φ ε (β - t ^ 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t ^ 2 - β) / ε) (2 * t / ε) t := by
    have := ((hasDerivAt_pow 2 t).sub_const β).div_const ε
    simpa using this
  have h2 := h1.arsinh
  show HasDerivAt (fun x => Real.arsinh ((x ^ 2 - β) / ε)) _ t
  convert h2 using 1
  unfold φ
  have hs : √(1 + ((t ^ 2 - β) / ε) ^ 2) = √((β - t ^ 2) ^ 2 + ε ^ 2) / ε := by
    rw [show 1 + ((t ^ 2 - β) / ε) ^ 2 = ((β - t ^ 2) ^ 2 + ε ^ 2) / ε ^ 2 by
      field_simp; ring]
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hε.le]
  rw [hs, smul_eq_mul]
  have : 0 < √((β - t ^ 2) ^ 2 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
  field_simp

lemma integral_Gf {ε : ℝ} (hε : 0 < ε) (β a b : ℝ) :
    ∫ t in a..b, 2 * t * φ ε (β - t ^ 2) = Gf ε β b - Gf ε β a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_Gf hε β t)
  apply Continuous.intervalIntegrable
  exact (continuous_const.mul continuous_id).mul
    ((continuous_φ hε).comp (continuous_const.sub (continuous_pow 2)))

lemma lintegral_Gf {ε : ℝ} (hε : 0 < ε) (β : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ t in Icc a b, ENNReal.ofReal (2 * t * φ ε (β - t ^ 2)) =
      ENNReal.ofReal (Gf ε β b - Gf ε β a) := by
  have hc : Continuous fun t : ℝ => 2 * t * φ ε (β - t ^ 2) :=
    (continuous_const.mul continuous_id).mul
      ((continuous_φ hε).comp (continuous_const.sub (continuous_pow 2)))
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, integral_Gf hε]
  · exact hc.integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have : 0 ≤ t := ha.trans ht.1
    have := φ_nonneg ε (β - t ^ 2)
    positivity

lemma lintegral_inv_sq {c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Ici c, ENNReal.ofReal (2 / t ^ 2) = ENNReal.ofReal (2 / c) := by
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have heq : ∀ t ∈ Ioi c, 2 / t ^ 2 = 2 * t ^ (-2 : ℝ) := by
    intro t ht
    have : 0 < t := hc.trans ht
    rw [Real.rpow_neg this.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast; ring
  have hint : IntegrableOn (fun t : ℝ => 2 * t ^ (-2 : ℝ)) (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hc).const_mul 2
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [heq t ht]),
    ← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hc]
    congr 1
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    field_simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have : 0 < t := hc.trans ht
    positivity

lemma arsinh_le_log {x : ℝ} (hx : 0 ≤ x) : Real.arsinh x ≤ Real.log (1 + 2 * x) := by
  unfold Real.arsinh
  have h1 : √(1 + x ^ 2) ≤ 1 + x := (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
  apply Real.log_le_log (by positivity)
  linarith

lemma log_le_two_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * √y := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy)
  rw [Real.log_sqrt hy.le] at h
  linarith

noncomputable def Aconst (c0 : ℝ) : ℝ := 2 * √(3 / c0 ^ 2 + 3)

noncomputable def Cj (c0 : ℝ) : ℝ := 4 / c0 + 2 * Aconst c0 + 2 * (√3 / c0)

lemma regionI_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {c0 β : ℝ} (hc0 : 0 < c0)
    (hβ : c0 ^ 2 / 2 < β) :
    1 / (2 * √(2 * β / 3)) * (Gf ε β (√(2 * β)) - Gf ε β (√(2 * β / 3))) ≤
      Aconst c0 + √3 / c0 * |Real.log ε| := by
  have hβ0 : 0 < β := lt_of_le_of_lt (by positivity) hβ
  set m := √(2 * β / 3) with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 (by positivity)
  have hGM : Gf ε β (√(2 * β)) = Real.arsinh (β / ε) := by
    unfold Gf; rw [Real.sq_sqrt (by positivity)]; ring_nf
  have hGm : Gf ε β m = - Real.arsinh (β / (3 * ε)) := by
    unfold Gf; rw [hm, Real.sq_sqrt (by positivity), ← Real.arsinh_neg]; ring_nf
  rw [hGM, hGm]
  have hmono : Real.arsinh (β / (3 * ε)) ≤ Real.arsinh (β / ε) := by
    rw [Real.arsinh_le_arsinh]
    apply div_le_div_of_nonneg_left hβ0.le hε0; linarith
  have hlogε : Real.log ε ≤ 0 := Real.log_nonpos hε0.le hε1
  have habs : |Real.log ε| = - Real.log ε := abs_of_nonpos hlogε
  have h1 : Real.arsinh (β / ε) ≤ 2 * √(1 + 2 * β) + |Real.log ε| := by
    refine (arsinh_le_log (by positivity)).trans ?_
    have : Real.log (1 + 2 * (β / ε)) ≤ Real.log ((1 + 2 * β) / ε) := by
      apply Real.log_le_log (by positivity)
      rw [le_div_iff₀ hε0]
      have e : (1 + 2 * (β / ε)) * ε = ε + 2 * β := by field_simp
      linarith
    rw [Real.log_div (by positivity) hε0.ne'] at this
    linarith [log_le_two_sqrt (show 0 < 1 + 2 * β by linarith)]
  have h2 : 2 * √(1 + 2 * β) / m ≤ Aconst c0 := by
    unfold Aconst
    rw [hm, mul_div_assoc, ← Real.sqrt_div' _ (by positivity)]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    have : 3 / c0 ^ 2 * (2 * β / 3) = 2 * β / c0 ^ 2 := by field_simp
    rw [add_mul, this]
    have : 1 ≤ 2 * β / c0 ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have h3 : 1 / m ≤ √3 / c0 := by
    rw [div_le_div_iff₀ hm0 hc0, one_mul]
    have : √3 * m = √(2 * β) := by
      rw [hm, ← Real.sqrt_mul (by norm_num)]; ring_nf
    rw [this, Real.le_sqrt hc0.le (by positivity)]
    linarith
  have hla : 0 ≤ |Real.log ε| := abs_nonneg _
  calc 1 / (2 * m) * (Real.arsinh (β / ε) - -Real.arsinh (β / (3 * ε)))
      ≤ 1 / (2 * m) * (2 * Real.arsinh (β / ε)) := by gcongr; linarith
    _ = Real.arsinh (β / ε) / m := by field_simp
    _ ≤ (2 * √(1 + 2 * β) + |Real.log ε|) / m := by gcongr
    _ = 2 * √(1 + 2 * β) / m + 1 / m * |Real.log ε| := by ring
    _ ≤ Aconst c0 + √3 / c0 * |Real.log ε| := by gcongr

lemma φ_le_two_div_sq {ε β t : ℝ} (ht : t ≠ 0) (h : t ^ 2 / 2 ≤ |β - t ^ 2|) :
    φ ε (β - t ^ 2) ≤ 2 / t ^ 2 := by
  have htp : 0 < t ^ 2 := by positivity
  have hne : β - t ^ 2 ≠ 0 := by
    intro h0; rw [h0, abs_zero] at h; linarith
  refine (φ_le_inv_abs ε _ hne).trans ?_
  rw [div_le_div_iff₀ (abs_pos.2 hne) htp]
  linarith

lemma measurable_K {ε : ℝ} (hε : 0 < ε) (β c0 : ℝ) :
    Measurable (Set.indicator (Ici c0) (fun t : ℝ => ENNReal.ofReal (φ ε (β - t ^ 2)))) := by
  apply Measurable.indicator _ measurableSet_Ici
  exact ((continuous_φ hε).comp (continuous_const.sub (continuous_pow 2))).measurable.ennreal_ofReal

lemma K_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {c0 : ℝ} (hc0 : 0 < c0) (β : ℝ) :
    ∫⁻ t, Set.indicator (Ici c0) (fun t : ℝ => ENNReal.ofReal (φ ε (β - t ^ 2))) t ≤
      ENNReal.ofReal (2 / c0 + (Aconst c0 + √3 / c0 * |Real.log ε|)) := by
  have hA : 0 ≤ Aconst c0 + √3 / c0 * |Real.log ε| := by unfold Aconst; positivity
  set F1 : ℝ → ENNReal := Set.indicator (Ici c0) (fun t => ENNReal.ofReal (2 / t ^ 2)) with hF1
  have hF1m : Measurable F1 := by
    apply Measurable.indicator _ measurableSet_Ici
    exact (measurable_const.div (measurable_id.pow_const 2)).ennreal_ofReal
  have hF1i : ∫⁻ t, F1 t = ENNReal.ofReal (2 / c0) := by
    rw [hF1, lintegral_indicator measurableSet_Ici, lintegral_inv_sq hc0]
  by_cases hβ : c0 ^ 2 / 2 < β
  · set m := √(2 * β / 3) with hm
    set M := √(2 * β) with hM
    have hβ0 : 0 < β := lt_of_le_of_lt (by positivity) hβ
    have hm0 : 0 < m := Real.sqrt_pos.2 (by positivity)
    have hmM : m ≤ M := Real.sqrt_le_sqrt (by linarith)
    set F2 : ℝ → ENNReal := Set.indicator (Icc m M)
      (fun t => ENNReal.ofReal (1 / (2 * m)) * ENNReal.ofReal (2 * t * φ ε (β - t ^ 2)))
    have hpt : ∀ t, Set.indicator (Ici c0) (fun t : ℝ => ENNReal.ofReal (φ ε (β - t ^ 2))) t
        ≤ F1 t + F2 t := by
      intro t
      by_cases ht : t ∈ Ici c0
      · rw [Set.indicator_of_mem ht]
        have ht0 : 0 < t := lt_of_lt_of_le hc0 ht
        by_cases hreg : t ^ 2 / 2 ≤ |β - t ^ 2|
        · refine le_add_right ?_
          rw [hF1, Set.indicator_of_mem ht]
          exact ENNReal.ofReal_le_ofReal (φ_le_two_div_sq ht0.ne' hreg)
        · refine le_add_left ?_
          push Not at hreg
          have h1 : 2 * β / 3 < t ^ 2 := by
            have := (abs_lt.1 hreg).2; linarith
          have h2 : t ^ 2 < 2 * β := by
            have := (abs_lt.1 hreg).1; linarith
          have htm : m ≤ t := by
            rw [hm, Real.sqrt_le_left ht0.le]; linarith
          have htM : t ≤ M := by
            rw [hM, Real.le_sqrt ht0.le (by positivity)]; linarith
          have hmem : t ∈ Icc m M := ⟨htm, htM⟩
          simp only [F2, Set.indicator_of_mem hmem]
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hφ := φ_nonneg ε (β - t ^ 2)
          have : 1 / (2 * m) * (2 * t * φ ε (β - t ^ 2)) = t / m * φ ε (β - t ^ 2) := by
            field_simp
          rw [this]
          have : 1 ≤ t / m := by rw [le_div_iff₀ hm0]; linarith
          nlinarith
      · rw [Set.indicator_of_notMem ht]; exact bot_le
    calc ∫⁻ t, Set.indicator (Ici c0) (fun t : ℝ => ENNReal.ofReal (φ ε (β - t ^ 2))) t
        ≤ ∫⁻ t, F1 t + F2 t := lintegral_mono hpt
      _ = (∫⁻ t, F1 t) + ∫⁻ t, F2 t := lintegral_add_left hF1m _
      _ = ENNReal.ofReal (2 / c0) + ENNReal.ofReal (1 / (2 * m)) *
            ENNReal.ofReal (Gf ε β M - Gf ε β m) := by
          rw [hF1i]
          congr 1
          simp only [F2]
          rw [lintegral_indicator measurableSet_Icc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_Gf hε0 β hm0.le hmM]
      _ = ENNReal.ofReal (2 / c0 + 1 / (2 * m) * (Gf ε β M - Gf ε β m)) := by
          have hG : 0 ≤ Gf ε β M - Gf ε β m := by
            unfold Gf
            rw [sub_nonneg, Real.arsinh_le_arsinh]
            gcongr
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have := regionI_bound hε0 hε1 hc0 hβ
          linarith
  · push Not at hβ
    have hpt : ∀ t, Set.indicator (Ici c0) (fun t : ℝ => ENNReal.ofReal (φ ε (β - t ^ 2))) t
        ≤ F1 t := by
      intro t
      by_cases ht : t ∈ Ici c0
      · rw [Set.indicator_of_mem ht, hF1, Set.indicator_of_mem ht]
        have ht0 : 0 < t := lt_of_lt_of_le hc0 ht
        apply ENNReal.ofReal_le_ofReal
        apply φ_le_two_div_sq ht0.ne'
        have : c0 ^ 2 ≤ t ^ 2 := by have : c0 ≤ t := ht; nlinarith
        have := sq_nonneg c0
        rw [abs_of_nonpos (by linarith)]
        linarith
      · rw [Set.indicator_of_notMem ht]; exact bot_le
    calc _ ≤ ∫⁻ t, F1 t := lintegral_mono hpt
      _ = _ := hF1i
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

lemma J_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {c0 : ℝ} (hc0 : 0 < c0) (β : ℝ) :
    ∫⁻ t, Set.indicator {t : ℝ | c0 ^ 2 ≤ t ^ 2}
        (fun t => ENNReal.ofReal (φ ε (β - t ^ 2))) t ≤
      ENNReal.ofReal (Cj c0 * (1 + |Real.log ε|)) := by
  set K := Set.indicator (Ici c0) (fun t : ℝ => ENNReal.ofReal (φ ε (β - t ^ 2))) with hK
  have hpt : ∀ t, Set.indicator {t : ℝ | c0 ^ 2 ≤ t ^ 2}
      (fun t => ENNReal.ofReal (φ ε (β - t ^ 2))) t ≤ K t + K (-t) := by
    intro t
    by_cases ht : c0 ^ 2 ≤ t ^ 2
    · rw [Set.indicator_of_mem (show t ∈ {t : ℝ | c0 ^ 2 ≤ t ^ 2} from ht)]
      have := sq_le_sq.1 ht
      rw [abs_of_pos hc0] at this
      rcases le_abs'.1 this with h | h
      · refine le_add_left ?_
        rw [hK, Set.indicator_of_mem (show -t ∈ Ici c0 by simp; linarith), φ_neg_sq]
      · refine le_add_right ?_
        rw [hK, Set.indicator_of_mem (show t ∈ Ici c0 from h)]
    · rw [Set.indicator_of_notMem (show t ∉ {t : ℝ | c0 ^ 2 ≤ t ^ 2} from ht)]
      exact bot_le
  have hla : 0 ≤ |Real.log ε| := abs_nonneg _
  calc _ ≤ ∫⁻ t, K t + K (-t) := lintegral_mono hpt
    _ = (∫⁻ t, K t) + ∫⁻ t, K (-t) := lintegral_add_left (measurable_K hε0 β c0) _
    _ = (∫⁻ t, K t) + ∫⁻ t, K t := by rw [lintegral_neg_eq_self K]
    _ ≤ ENNReal.ofReal (2 / c0 + (Aconst c0 + √3 / c0 * |Real.log ε|)) +
        ENNReal.ofReal (2 / c0 + (Aconst c0 + √3 / c0 * |Real.log ε|)) :=
          add_le_add (K_bound hε0 hε1 hc0 β) (K_bound hε0 hε1 hc0 β)
    _ = ENNReal.ofReal (2 * (2 / c0 + (Aconst c0 + √3 / c0 * |Real.log ε|))) := by
          have : 0 ≤ 2 / c0 + (Aconst c0 + √3 / c0 * |Real.log ε|) := by
            unfold Aconst; positivity
          rw [← ENNReal.ofReal_add this this]; ring_nf
    _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          unfold Cj
          have hA : 0 ≤ Aconst c0 := by unfold Aconst; positivity
          have : 0 ≤ √3 / c0 := by positivity
          have e : (4 / c0 + 2 * Aconst c0 + 2 * (√3 / c0)) * (1 + |Real.log ε|) =
              2 * (2 / c0 + (Aconst c0 + √3 / c0 * |Real.log ε|)) +
              (2 * (√3 / c0) + 4 / c0 * |Real.log ε| + 2 * Aconst c0 * |Real.log ε|) := by ring
          rw [e]
          have h1 := mul_nonneg hA hla
          have h2 := mul_nonneg (show (0:ℝ) ≤ 4 / c0 by positivity) hla
          linarith

lemma r_integral_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (α : ℝ) :
    ∫ y in Ioo (0 : ℝ) 1, y * φ ε (α - y ^ 2) ≤ 4 + |Real.log ε| := by
  have hc : Continuous fun y : ℝ => y * φ ε (α - y ^ 2) :=
    continuous_id.mul ((continuous_φ hε0).comp (continuous_const.sub (continuous_pow 2)))
  have hla : 0 ≤ |Real.log ε| := abs_nonneg _
  by_cases hα : -1 < α ∧ α < 2
  · have e1 : ∫ y in Ioo (0 : ℝ) 1, y * φ ε (α - y ^ 2) =
        (1 / 2) * ∫ y in (0 : ℝ)..1, 2 * y * φ ε (α - y ^ 2) := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      congr 1; ext y; ring
    rw [e1, integral_Gf hε0]
    unfold Gf
    have hb : ∀ x : ℝ, x ≤ 2 / ε → Real.arsinh x ≤ 4 + |Real.log ε| := by
      intro x hx
      have h2 : Real.arsinh x ≤ Real.arsinh (2 / ε) := Real.arsinh_le_arsinh.2 hx
      have h3 := arsinh_le_log (show (0 : ℝ) ≤ 2 / ε by positivity)
      have h4 : Real.log (1 + 2 * (2 / ε)) ≤ Real.log (5 / ε) := by
        apply Real.log_le_log (by positivity)
        rw [le_div_iff₀ hε0]
        have e : (1 + 2 * (2 / ε)) * ε = ε + 4 := by field_simp; ring
        linarith
      rw [Real.log_div (by norm_num) hε0.ne'] at h4
      have h5 : Real.log 5 ≤ 4 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num); linarith
      have h6 : - Real.log ε ≤ |Real.log ε| := neg_le_abs _
      linarith
    have ha := hb ((1 ^ 2 - α) / ε) (by
      apply div_le_div_of_nonneg_right _ hε0.le; linarith [hα.1])
    have hb' := hb (α / ε) (by apply div_le_div_of_nonneg_right _ hε0.le; linarith [hα.2])
    have : (0 ^ 2 - α) / ε = -(α / ε) := by ring
    rw [this, Real.arsinh_neg]
    linarith
  · have hle : ∀ y ∈ Ioo (0 : ℝ) 1, y * φ ε (α - y ^ 2) ≤ 1 := by
      intro y hy
      have hy0 := hy.1; have hy1 := hy.2
      have hy2 : y ^ 2 < 1 := by nlinarith
      have hfar : 1 ≤ |α - y ^ 2| := by
        rcases not_and_or.1 hα with h | h
        · push Not at h
          rw [abs_of_nonpos (by nlinarith)]; nlinarith
        · push Not at h
          rw [abs_of_nonneg (by nlinarith)]; nlinarith
      have hne : α - y ^ 2 ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hfar; linarith
      have hφ : φ ε (α - y ^ 2) ≤ 1 := (φ_le_inv_abs ε _ hne).trans
        (by rw [div_le_one (by linarith)]; exact hfar)
      have := φ_nonneg ε (α - y ^ 2)
      nlinarith
    calc ∫ y in Ioo (0 : ℝ) 1, y * φ ε (α - y ^ 2) ≤ ∫ y in Ioo (0 : ℝ) 1, (1 : ℝ) :=
          setIntegral_mono_on (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
            (continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
            measurableSet_Ioo hle
      _ = 1 := by simp
      _ ≤ 4 + |Real.log ε| := by linarith

/-- Volume constant of the unit ball. -/
noncomputable def Vb (k : ℕ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)).toReal

lemma ball_bound (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (α : ℝ) :
    ∫⁻ w : EuclideanSpace ℝ (Fin (k + 2)), Set.indicator (Metric.ball 0 1)
        (fun w => ENNReal.ofReal (φ ε (α - ‖w‖ ^ 2))) w ≤
      ENNReal.ofReal ((k + 2) * Vb k * (4 + |Real.log ε|)) := by
  set f : ℝ → ℝ := Set.indicator (Iio 1) (fun r => φ ε (α - r ^ 2)) with hf
  have hcφ : Continuous fun r : ℝ => φ ε (α - r ^ 2) :=
    (continuous_φ hε0).comp (continuous_const.sub (continuous_pow 2))
  have heq : ∀ w : EuclideanSpace ℝ (Fin (k + 2)), Set.indicator (Metric.ball 0 1)
      (fun w => ENNReal.ofReal (φ ε (α - ‖w‖ ^ 2))) w = ENNReal.ofReal (f ‖w‖) := by
    intro w
    by_cases hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1
    · rw [Set.indicator_of_mem hw, hf, Set.indicator_of_mem]
      simpa using hw
    · rw [Set.indicator_of_notMem hw, hf, Set.indicator_of_notMem]
      · simp
      · simpa using hw
  have hint : Integrable (fun w : EuclideanSpace ℝ (Fin (k + 2)) => f ‖w‖) := by
    have h1 : IntegrableOn (fun w : EuclideanSpace ℝ (Fin (k + 2)) => φ ε (α - ‖w‖ ^ 2))
        (Metric.ball 0 1) :=
      ((hcφ.comp continuous_norm).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
    have h2 := h1.integrable_indicator Metric.isOpen_ball.measurableSet
    refine h2.congr (Filter.Eventually.of_forall fun w => ?_)
    dsimp only
    by_cases hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1
    · rw [Set.indicator_of_mem hw, hf, Set.indicator_of_mem (show ‖w‖ ∈ Iio 1 by simpa using hw)]
    · rw [Set.indicator_of_notMem hw, hf,
        Set.indicator_of_notMem (show ‖w‖ ∉ Iio 1 by simpa using hw)]
  have hfnn : ∀ r, 0 ≤ f r := by
    intro r; rw [hf]; by_cases hr : r ∈ Iio 1
    · rw [Set.indicator_of_mem hr]; exact φ_nonneg _ _
    · rw [Set.indicator_of_notMem hr]
  rw [lintegral_congr heq, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun w => hfnn _)]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin]
  have hrad : ∫ y in Ioi (0 : ℝ), y ^ (k + 2 - 1) • f y ≤ 4 + |Real.log ε| := by
    have e : ∫ y in Ioi (0 : ℝ), y ^ (k + 2 - 1) • f y =
        ∫ y in Ioo (0 : ℝ) 1, y ^ (k + 1) * φ ε (α - y ^ 2) := by
      have : (fun y : ℝ => y ^ (k + 2 - 1) • f y) =
          Set.indicator (Iio 1) (fun y => y ^ (k + 1) * φ ε (α - y ^ 2)) := by
        ext y
        rw [hf, smul_eq_mul]
        by_cases hy : y ∈ Iio 1
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; rfl
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
      rw [this, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
    rw [e]
    refine le_trans ?_ (r_integral_bound hε0 hε1 α)
    apply setIntegral_mono_on
    · exact ((continuous_pow (k + 1)).mul hcφ).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · exact (continuous_id.mul hcφ).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · exact measurableSet_Ioo
    · intro y hy
      have := φ_nonneg ε (α - y ^ 2)
      apply mul_le_mul_of_nonneg_right _ this
      exact pow_le_of_le_one hy.1.le hy.2.le (by omega)
  have hV : 0 ≤ (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)).toReal :=
    ENNReal.toReal_nonneg
  rw [nsmul_eq_mul, smul_eq_mul, Measure.real]
  unfold Vb
  push_cast
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_left hrad hV

lemma norm_sq_eq_sum {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ ^ 2 = ∑ j, (x j) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

/-- The weight in the remaining `k + 1` coordinates. -/
noncomputable def Gt (k : ℕ) (u : Fin (k + 1) → ℝ) : ℝ := 1 / (1 + ∑ j, (u j) ^ 2) ^ (k + 2)

lemma continuous_Gt (k : ℕ) : Continuous (Gt k) := by
  unfold Gt
  refine Continuous.div continuous_const (by fun_prop) fun u => ?_
  positivity

noncomputable def Kc (k : ℕ) : ENNReal := ∫⁻ y : Fin (k + 1) → ℝ, ENNReal.ofReal (Gt k y)

lemma Kc_lt_top (k : ℕ) : Kc k < ⊤ := by
  unfold Kc
  have hm : Measurable fun y : Fin (k + 1) → ℝ => ENNReal.ofReal (Gt k y) :=
    (continuous_Gt k).measurable.ennreal_ofReal
  rw [← (PiLp.volume_preserving_ofLp (Fin (k + 1))).lintegral_comp hm]
  have hfin := finite_integral_one_add_norm (E := EuclideanSpace ℝ (Fin (k + 1)))
    (μ := volume) (r := 2 * (k + 2)) (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)
  have hle : ∀ x : EuclideanSpace ℝ (Fin (k + 1)), ENNReal.ofReal (Gt k (WithLp.ofLp x)) ≤
      ENNReal.ofReal (2 ^ (k + 2)) * ENNReal.ofReal ((1 + ‖x‖) ^ (-(2 * ((k : ℝ) + 2)))) := by
    intro x
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold Gt
    have hs : ∑ j, (WithLp.ofLp x j) ^ 2 = ‖x‖ ^ 2 := (norm_sq_eq_sum x).symm
    rw [hs]
    have hn := norm_nonneg x
    have h1 : 0 < 1 + ‖x‖ := by linarith
    rw [Real.rpow_neg h1.le, show (2 * ((k : ℝ) + 2)) = ((2 * (k + 2) : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul]
    rw [← div_eq_mul_inv, ← div_pow, one_div, ← inv_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (‖x‖ - 1)]
  calc ∫⁻ x : EuclideanSpace ℝ (Fin (k + 1)), ENNReal.ofReal (Gt k (WithLp.ofLp x))
      ≤ ∫⁻ x : EuclideanSpace ℝ (Fin (k + 1)), ENNReal.ofReal (2 ^ (k + 2)) *
          ENNReal.ofReal ((1 + ‖x‖) ^ (-(2 * ((k : ℝ) + 2)))) := lintegral_mono hle
    _ = ENNReal.ofReal (2 ^ (k + 2)) * ∫⁻ x : EuclideanSpace ℝ (Fin (k + 1)),
          ENNReal.ofReal ((1 + ‖x‖) ^ (-(2 * ((k : ℝ) + 2)))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simpa using hfin)

/-- The slice integrand in coordinates `(t, y)`, `t` the distinguished coordinate. -/
noncomputable def Fsl (k : ℕ) (ε α c0 : ℝ) (z' : Fin (k + 1) → ℝ)
    (p : ℝ × (Fin (k + 1) → ℝ)) : ENNReal :=
  Set.indicator {t : ℝ | c0 ^ 2 ≤ t ^ 2}
      (fun t => ENNReal.ofReal (φ ε ((α - ∑ j, (p.2 j) ^ 2) - t ^ 2))) p.1 *
    ENNReal.ofReal (Gt k (p.2 - z'))

lemma measurable_Fsl (k : ℕ) {ε : ℝ} (hε : 0 < ε) (α c0 : ℝ) (z' : Fin (k + 1) → ℝ) :
    Measurable (Fsl k ε α c0 z') := by
  unfold Fsl
  apply Measurable.mul
  · have hs : MeasurableSet {p : ℝ × (Fin (k + 1) → ℝ) | c0 ^ 2 ≤ p.1 ^ 2} :=
      measurableSet_le measurable_const (measurable_fst.pow_const 2)
    have : (fun p : ℝ × (Fin (k + 1) → ℝ) => Set.indicator {t : ℝ | c0 ^ 2 ≤ t ^ 2}
        (fun t => ENNReal.ofReal (φ ε ((α - ∑ j, (p.2 j) ^ 2) - t ^ 2))) p.1) =
        Set.indicator {p : ℝ × (Fin (k + 1) → ℝ) | c0 ^ 2 ≤ p.1 ^ 2}
          (fun p => ENNReal.ofReal (φ ε ((α - ∑ j, (p.2 j) ^ 2) - p.1 ^ 2))) := by
      ext p
      by_cases h : c0 ^ 2 ≤ p.1 ^ 2
      · rw [Set.indicator_of_mem (show p.1 ∈ {t : ℝ | c0 ^ 2 ≤ t ^ 2} from h),
          Set.indicator_of_mem (show p ∈ {p : ℝ × (Fin (k + 1) → ℝ) | c0 ^ 2 ≤ p.1 ^ 2} from h)]
      · rw [Set.indicator_of_notMem (show p.1 ∉ {t : ℝ | c0 ^ 2 ≤ t ^ 2} from h),
          Set.indicator_of_notMem
            (show p ∉ {p : ℝ × (Fin (k + 1) → ℝ) | c0 ^ 2 ≤ p.1 ^ 2} from h)]
    rw [this]
    apply Measurable.indicator _ hs
    apply Measurable.ennreal_ofReal
    apply ((continuous_φ hε).comp _).measurable
    fun_prop
  · exact ((continuous_Gt k).comp (by fun_prop)).measurable.ennreal_ofReal

lemma slice_bound (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (α : ℝ) {c0 : ℝ} (hc0 : 0 < c0)
    (z' : Fin (k + 1) → ℝ) :
    ∫⁻ p : ℝ × (Fin (k + 1) → ℝ), Fsl k ε α c0 z' p ≤
      ENNReal.ofReal (Cj c0 * (1 + |Real.log ε|)) * Kc k := by
  rw [Measure.volume_eq_prod, ← lintegral_prod_swap]
  refine (lintegral_prod_le _).trans ?_
  calc ∫⁻ y, ∫⁻ t, Fsl k ε α c0 z' (y, t).swap
      ≤ ∫⁻ y : Fin (k + 1) → ℝ, ENNReal.ofReal (Cj c0 * (1 + |Real.log ε|)) *
          ENNReal.ofReal (Gt k (y - z')) := by
        apply lintegral_mono
        intro y
        simp only [Fsl, Prod.swap_prod_mk]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact J_bound hε0 hε1 hc0 _
    _ = ENNReal.ofReal (Cj c0 * (1 + |Real.log ε|)) *
          ∫⁻ y : Fin (k + 1) → ℝ, ENNReal.ofReal (Gt k (y - z')) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
        rw [lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (Gt k y)) z']
        rfl

lemma Φ_eq (k : ℕ) (i : Fin (k + 2)) (w : EuclideanSpace ℝ (Fin (k + 2))) :
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) i (WithLp.ofLp w) =
      (w i, fun j => w (i.succAbove j)) := by
  simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv]
  rfl

lemma lintegral_slice (k : ℕ) (i : Fin (k + 2)) (F : ℝ × (Fin (k + 1) → ℝ) → ENNReal)
    (hF : Measurable F) :
    ∫⁻ w : EuclideanSpace ℝ (Fin (k + 2)), F (w i, fun j => w (i.succAbove j)) =
      ∫⁻ p, F p := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) i).comp
    (PiLp.volume_preserving_ofLp (Fin (k + 2)))
  rw [← hmp.lintegral_comp hF]
  congr 1

end MO94568

namespace MO94568

open OMA.S_mo_94568

lemma integrand_eq {d : ℕ} (ε α : ℝ) (w z : EuclideanSpace ℝ (Fin d)) :
    1 / ‖((α - ‖w‖ ^ 2 : ℝ) : ℂ) + (ε : ℂ) * Complex.I‖ * (1 / bracket (w - z) ^ (2 * d)) =
      φ ε (α - ‖w‖ ^ 2) * (1 / (1 + ‖w - z‖ ^ 2) ^ d) := by
  rw [Complex.norm_add_mul_I]
  unfold bracket φ
  rw [pow_mul, Real.sq_sqrt (by positivity)]

theorem main_bound (k : ℕ) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∀ (z : EuclideanSpace ℝ (Fin (k + 2))) (α : ℝ),
        ∫⁻ w : EuclideanSpace ℝ (Fin (k + 2)),
            ENNReal.ofReal (1 / ‖((α - ‖w‖ ^ 2 : ℝ) : ℂ) + (ε : ℂ) * Complex.I‖ *
              (1 / bracket (w - z) ^ (2 * (k + 2)))) ≤
          ENNReal.ofReal (C * |Real.log ε|) := by
  set c0 : ℝ := 1 / ((k : ℝ) + 2) with hc0def
  have hc0 : 0 < c0 := by positivity
  set Kr := (Kc k).toReal with hKr
  have hKr0 : 0 ≤ Kr := ENNReal.toReal_nonneg
  have hVb : 0 ≤ Vb k := ENNReal.toReal_nonneg
  have hCj : 0 ≤ Cj c0 := by unfold Cj Aconst; positivity
  refine ⟨(4 * ((k + 2) * Vb k) + (k + 2) * Kr * Cj c0) * (1 + 1 / Real.log 2), ?_⟩
  intro ε hε0 hε1 z α
  have hε1' : ε ≤ 1 := by linarith
  set L := |Real.log ε| with hL
  have hL2 : Real.log 2 ≤ L := by
    have h1 : Real.log ε ≤ Real.log (1 / 2) := Real.log_le_log hε0 hε1
    rw [one_div, Real.log_inv] at h1
    rw [hL, abs_of_nonpos (by linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)])]
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set A : EuclideanSpace ℝ (Fin (k + 2)) → ENNReal := Set.indicator (Metric.ball 0 1)
    (fun w => ENNReal.ofReal (φ ε (α - ‖w‖ ^ 2))) with hA
  have hAm : Measurable A := by
    apply Measurable.indicator _ Metric.isOpen_ball.measurableSet
    exact ((continuous_φ hε0).comp (continuous_const.sub
      (continuous_norm.pow 2))).measurable.ennreal_ofReal
  set B : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 2)) → ENNReal := fun i w =>
    Fsl k ε α c0 (fun j => z (i.succAbove j)) (w i, fun j => w (i.succAbove j)) with hB
  have hBm : ∀ i, Measurable (B i) := by
    intro i
    exact (measurable_Fsl k hε0 α c0 _).comp (by fun_prop)
  have hpt : ∀ w : EuclideanSpace ℝ (Fin (k + 2)),
      ENNReal.ofReal (1 / ‖((α - ‖w‖ ^ 2 : ℝ) : ℂ) + (ε : ℂ) * Complex.I‖ *
        (1 / bracket (w - z) ^ (2 * (k + 2)))) ≤ A w + ∑ i, B i w := by
    intro w
    rw [integrand_eq]
    have hφ := φ_nonneg ε (α - ‖w‖ ^ 2)
    by_cases hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1
    · refine le_add_right ?_
      rw [hA, Set.indicator_of_mem hw]
      apply ENNReal.ofReal_le_ofReal
      have : 1 / (1 + ‖w - z‖ ^ 2) ^ (k + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ (by nlinarith [sq_nonneg ‖w - z‖])
      nlinarith [show 0 ≤ 1 / (1 + ‖w - z‖ ^ 2) ^ (k + 2) by positivity]
    · refine le_add_left ?_
      have hw1 : 1 ≤ ‖w‖ := by simpa using hw
      obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => (w j) ^ 2)
        Finset.univ_nonempty
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => bot_le)
        (Finset.mem_univ i))
      simp only [hB, Fsl]
      have hsum : ∑ j, (w j) ^ 2 = (w i) ^ 2 + ∑ j, (w (i.succAbove j)) ^ 2 :=
        Fin.sum_univ_succAbove _ i
      have hnorm : ‖w‖ ^ 2 = (w i) ^ 2 + ∑ j, (w (i.succAbove j)) ^ 2 := by
        rw [norm_sq_eq_sum, hsum]
      have hbig : c0 ^ 2 ≤ (w i) ^ 2 := by
        have h1 : ‖w‖ ^ 2 ≤ ((k : ℝ) + 2) * (w i) ^ 2 := by
          rw [norm_sq_eq_sum]
          have := Finset.sum_le_card_nsmul Finset.univ (fun j => (w j) ^ 2) ((w i) ^ 2)
            (fun j hj => hi j hj)
          simpa using this
        have h2 : 1 ≤ ‖w‖ ^ 2 := by nlinarith
        rw [hc0def, div_pow, one_pow, div_le_iff₀ (by positivity)]
        have hk : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        nlinarith [sq_nonneg (w i)]
      have e1 : α - ∑ j, (w (i.succAbove j)) ^ 2 - (w i) ^ 2 = α - ‖w‖ ^ 2 := by
        rw [hnorm]; ring
      rw [Set.indicator_of_mem (show w i ∈ {t : ℝ | c0 ^ 2 ≤ t ^ 2} from hbig)]
      simp only []
      rw [e1, ← ENNReal.ofReal_mul hφ]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ hφ
      unfold Gt
      apply one_div_le_one_div_of_le (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      have : ‖w - z‖ ^ 2 = (w i - z i) ^ 2 + ∑ j, (w (i.succAbove j) - z (i.succAbove j)) ^ 2 := by
        rw [norm_sq_eq_sum, Fin.sum_univ_succAbove _ i]
        simp
      rw [this]
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (w i - z i)]
  calc _ ≤ ∫⁻ w, A w + ∑ i, B i w := lintegral_mono hpt
    _ = (∫⁻ w, A w) + ∑ i, ∫⁻ w, B i w := by
        rw [lintegral_add_left hAm, lintegral_finsetSum _ (fun i _ => hBm i)]
    _ ≤ ENNReal.ofReal ((k + 2) * Vb k * (4 + L)) +
          ∑ _i : Fin (k + 2), ENNReal.ofReal (Cj c0 * (1 + L) * Kr) := by
        gcongr with i
        · exact ball_bound k hε0 hε1' α
        · simp only [hB]
          rw [lintegral_slice k i _ (measurable_Fsl k hε0 α c0 _)]
          refine (slice_bound k hε0 hε1' α hc0 _).trans (le_of_eq ?_)
          conv_rhs => rw [ENNReal.ofReal_mul' hKr0, hKr, ENNReal.ofReal_toReal (Kc_lt_top k).ne]
    _ = ENNReal.ofReal ((k + 2) * Vb k * (4 + L) + (k + 2) * (Cj c0 * (1 + L) * Kr)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        push_cast; ring_nf
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hL0 : 0 ≤ L := abs_nonneg _
        have h1 : 1 + L ≤ (1 + 1 / Real.log 2) * L := by
          have : 1 ≤ L / Real.log 2 := by rw [le_div_iff₀ hlog2]; linarith
          rw [add_mul, one_mul, one_div, ← div_eq_inv_mul]; linarith
        have hP : 0 ≤ 4 * ((k + 2) * Vb k) + (k + 2) * Kr * Cj c0 := by positivity
        calc (k + 2) * Vb k * (4 + L) + (k + 2) * (Cj c0 * (1 + L) * Kr)
            ≤ (4 * ((k + 2) * Vb k) + (k + 2) * Kr * Cj c0) * (1 + L) := by
              have : 0 ≤ (k + 2) * Vb k * L := by positivity
              nlinarith
          _ ≤ (4 * ((k + 2) * Vb k) + (k + 2) * Kr * Cj c0) * ((1 + 1 / Real.log 2) * L) :=
              mul_le_mul_of_nonneg_left h1 hP
          _ = _ := by ring

end MO94568

theorem OMA.solution : type_of% @OMA.S_mo_94568.main := by
  intro d hd
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  exact MO94568.main_bound k
