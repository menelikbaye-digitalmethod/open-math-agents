import OMAStatements.S_mo_82357
import Mathlib

namespace OMA.Mo82357

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev D2 := Metric.closedBall (0 : E2) 1

noncomputable def mkE2 (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

lemma mkE2_zero (x y : ℝ) : mkE2 x y 0 = x := by rfl

lemma mkE2_one (x y : ℝ) : mkE2 x y 1 = y := by rfl

lemma norm_sq_eq (p : E2) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

lemma mem_D2_iff (p : E2) : p ∈ D2 ↔ (p 0) ^ 2 + (p 1) ^ 2 ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, ← norm_sq_eq]
  constructor
  · intro h
    nlinarith [norm_nonneg p]
  · intro h
    nlinarith [norm_nonneg p]

lemma mem_S2_iff (p : E2) : p ∈ Metric.sphere (0 : E2) 1 ↔ (p 0) ^ 2 + (p 1) ^ 2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right, ← norm_sq_eq]
  constructor
  · intro h
    rw [h, one_pow]
  · intro h
    nlinarith [norm_nonneg p]

lemma continuous_mkE2 {α : Type*} [TopologicalSpace α] {fx fy : α → ℝ}
    (hx : Continuous fx) (hy : Continuous fy) : Continuous (fun a => mkE2 (fx a) (fy a)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact hx
  · exact hy

noncomputable def sineCurve (x : ℝ) : ℝ :=
  if x = 0 then 0 else (1 / 2 : ℝ) * (1 - x ^ 2) * Real.sin (Real.pi / x)

lemma abs_sineCurve_le {x : ℝ} (hx : x ^ 2 ≤ 1) : |sineCurve x| ≤ (1 / 2 : ℝ) * (1 - x ^ 2) := by
  by_cases h0 : x = 0
  · subst h0
    simp [sineCurve]
  · simp only [sineCurve, h0, ↓reduceIte]
    have h1 : 0 ≤ (1 / 2 : ℝ) * (1 - x ^ 2) := by linarith
    calc
      |(1 / 2 : ℝ) * (1 - x ^ 2) * Real.sin (Real.pi / x)|
          = |(1 / 2 : ℝ) * (1 - x ^ 2)| * |Real.sin (Real.pi / x)| := abs_mul _ _
      _ = (1 / 2 : ℝ) * (1 - x ^ 2) * |Real.sin (Real.pi / x)| := by
            rw [abs_of_nonneg h1]
      _ ≤ (1 / 2 : ℝ) * (1 - x ^ 2) * 1 := by
            gcongr
            exact Real.abs_sin_le_one _
      _ = (1 / 2 : ℝ) * (1 - x ^ 2) := mul_one _

noncomputable def clamp (y : ℝ) : ℝ := max (-1 / 2 : ℝ) (min (1 / 2 : ℝ) y)

lemma continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

lemma sub_clamp_eq_zero {y : ℝ} (hy : |y| ≤ 1 / 2) : y - clamp y = 0 := by
  obtain ⟨hlo, hhi⟩ := abs_le.1 hy
  rw [clamp, min_eq_right hhi, max_eq_right (by linarith : (-1 / 2 : ℝ) ≤ y), sub_self]

lemma sub_clamp_pos {y : ℝ} (hy : 1 / 2 < y) : 0 < y - clamp y := by
  have h1 : clamp y = 1 / 2 := by
    simp only [clamp, min_eq_left hy.le]
    norm_num
  linarith

lemma sub_clamp_neg {y : ℝ} (hy : y < -1 / 2) : y - clamp y < 0 := by
  have h1 : clamp y = -1 / 2 := by
    have h2 : min (1 / 2 : ℝ) y = y := min_eq_right (by linarith)
    simp only [clamp, h2, max_eq_left hy.le]
  linarith

lemma sub_clamp_nonneg_of_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ y - clamp y := by
  by_cases h : y ≤ 1 / 2
  · have h1 : clamp y = y := by
      simp only [clamp, min_eq_right h, max_eq_right (by linarith : (-1 / 2 : ℝ) ≤ y)]
    linarith
  · exact (sub_clamp_pos (lt_of_not_ge h)).le

lemma sub_clamp_nonpos_of_nonpos {y : ℝ} (hy : y ≤ 0) : y - clamp y ≤ 0 := by
  by_cases h : -1 / 2 ≤ y
  · have h1 : clamp y = y := by
      simp only [clamp, min_eq_right (by linarith : y ≤ 1 / 2), max_eq_right h]
    linarith
  · exact (sub_clamp_neg (lt_of_not_ge h)).le

lemma abs_sub_clamp_le {y : ℝ} (hy : |y| ≤ 1) : |y - clamp y| ≤ 1 / 2 := by
  obtain ⟨hlo, hhi⟩ := abs_le.1 hy
  rw [abs_le]
  have hcm : (-1 / 2 : ℝ) ≤ clamp y ∧ clamp y ≤ 1 / 2 := by
    constructor
    · exact le_max_left _ _
    · exact max_le (by norm_num) (min_le_left _ _)
  constructor <;> cases le_total y (1 / 2) <;> cases le_total y (-1 / 2) <;>
    simp only [clamp, min_def, max_def] <;> split_ifs <;> linarith

noncomputable def g0 (x y : ℝ) : ℝ := |x| * (y - sineCurve x) + (y - clamp y)

lemma continuous_g0 : Continuous (fun p : ℝ × ℝ => g0 p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x0, y0⟩
  by_cases hx0 : x0 = 0
  · subst hx0
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hcl : ContinuousAt (fun p : ℝ × ℝ => p.2 - clamp p.2) (0, y0) :=
      continuous_snd.continuousAt.sub (continuous_clamp.comp continuous_snd).continuousAt
    obtain ⟨δ1, hδ1, hclδ⟩ := Metric.continuousAt_iff.1 hcl (ε / 2) (half_pos hε)
    let M : ℝ := |y0| + 3 / 2
    have hM : 0 < M := by positivity
    refine ⟨min (min 1 δ1) (ε / (2 * M)), by positivity, ?_⟩
    rintro ⟨x, y⟩ hxy
    rw [Prod.dist_eq, max_lt_iff] at hxy
    simp only [Real.dist_eq, sub_zero] at hxy
    have hxs : |x| < 1 := lt_of_lt_of_le hxy.1 (le_trans (min_le_left _ _) (min_le_left _ _))
    have hxM : |x| < ε / (2 * M) := lt_of_lt_of_le hxy.1 (min_le_right _ _)
    have hy1 : |y - y0| < 1 := lt_of_lt_of_le hxy.2 (le_trans (min_le_left _ _) (min_le_left _ _))
    have hd1 : dist (x, y) (0, y0) < δ1 := by
      rw [Prod.dist_eq, max_lt_iff]
      simp only [Real.dist_eq, sub_zero]
      exact ⟨lt_of_lt_of_le hxy.1 (le_trans (min_le_left _ _) (min_le_right _ _)),
        lt_of_lt_of_le hxy.2 (le_trans (min_le_left _ _) (min_le_right _ _))⟩
    have hdiff := hclδ hd1
    rw [Real.dist_eq] at hdiff ⊢
    have hsx : |sineCurve x| ≤ 1 / 2 := by
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_lt.1 hxs]
      have h1 := abs_sineCurve_le hx2
      have h2 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
      linarith
    have hyM : |y - sineCurve x| ≤ M := by
      have hyb : |y| ≤ |y0| + 1 := by
        have := abs_sub_abs_le_abs_sub y y0
        linarith
      calc
        |y - sineCurve x| ≤ |y| + |sineCurve x| := abs_sub _ _
        _ ≤ (|y0| + 1) + 1 / 2 := add_le_add hyb hsx
        _ = M := by ring
    have hg00 : g0 0 y0 = y0 - clamp y0 := by simp [g0]
    rw [hg00]
    calc
      |g0 x y - (y0 - clamp y0)|
          = |(|x| * (y - sineCurve x)) + ((y - clamp y) - (y0 - clamp y0))| := by
            simp only [g0]; ring_nf
      _ ≤ |x| * |y - sineCurve x| + |(y - clamp y) - (y0 - clamp y0)| := by
            have := abs_add_le (|x| * (y - sineCurve x)) ((y - clamp y) - (y0 - clamp y0))
            simpa [abs_mul, abs_abs] using this
      _ ≤ |x| * M + |(y - clamp y) - (y0 - clamp y0)| := by gcongr
      _ < (ε / (2 * M)) * M + ε / 2 := by
            refine add_lt_add ?_ hdiff
            exact (mul_lt_mul_iff_left₀ hM).2 hxM
      _ = ε := by field_simp; ring
  · have hs : ContinuousAt sineCurve x0 := by
      have hopen : {x : ℝ | x ≠ 0} ∈ nhds x0 := isOpen_ne.mem_nhds hx0
      have hcon : ContinuousOn sineCurve {x : ℝ | x ≠ 0} := by
        intro x hx
        have hne : x ≠ 0 := hx
        have heq : sineCurve =ᶠ[nhdsWithin x {x : ℝ | x ≠ 0}]
            fun t => (1 / 2 : ℝ) * (1 - t ^ 2) * Real.sin (Real.pi / t) := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
          simp [sineCurve, ht]
        have hcat : ContinuousAt
            (fun t => (1 / 2 : ℝ) * (1 - t ^ 2) * Real.sin (Real.pi / t)) x :=
          ((continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.pow 2))).mul
            (Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id hne)))
        exact hcat.continuousWithinAt.congr_of_eventuallyEq heq (by simp [sineCurve, hne])
      exact (hcon x0 hx0).continuousAt hopen
    have hg0_cont : ContinuousAt (fun p : ℝ × ℝ =>
        |p.1| * (p.2 - sineCurve p.1) + (p.2 - clamp p.2)) (x0, y0) := by
      refine ContinuousAt.add ?_ ?_
      · exact (continuous_abs.comp continuous_fst).continuousAt.mul
          (continuous_snd.continuousAt.sub (Filter.Tendsto.comp hs (continuous_fst.continuousAt (x := (x0, y0)))))
      · exact continuous_snd.continuousAt.sub (continuous_clamp.comp continuous_snd).continuousAt
    exact hg0_cont

lemma abs_g0_le_two {x y : ℝ} (hxy : x ^ 2 + y ^ 2 ≤ 1) : |g0 x y| ≤ 2 := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
  have hx1 : |x| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hy1 : |y| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hsx : |sineCurve x| ≤ 1 / 2 := by
    have h1 := abs_sineCurve_le hx2
    have h2 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    linarith
  have hsc : |y - clamp y| ≤ 1 / 2 := abs_sub_clamp_le hy1
  calc
    |g0 x y| ≤ |x| * |y - sineCurve x| + |y - clamp y| := by
          have := abs_add_le (|x| * (y - sineCurve x)) (y - clamp y)
          simpa [g0, abs_mul, abs_abs] using this
    _ ≤ 1 * (|y| + |sineCurve x|) + 1 / 2 := by
          refine add_le_add ?_ hsc
          calc
            |x| * |y - sineCurve x| ≤ 1 * |y - sineCurve x| :=
              mul_le_mul_of_nonneg_right hx1 (abs_nonneg _)
            _ ≤ 1 * (|y| + |sineCurve x|) := by
              gcongr; exact abs_sub _ _
    _ ≤ 1 * (1 + 1 / 2) + 1 / 2 := by linarith
    _ = 2 := by norm_num

noncomputable def g1 (x y : ℝ) : ℝ := (1 / 2 : ℝ) * Real.sqrt (1 - x ^ 2) * g0 x y

lemma continuous_g1 : Continuous (fun p : ℝ × ℝ => g1 p.1 p.2) :=
  (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2)))).mul
    continuous_g0

lemma abs_g1_le {x y : ℝ} (hxy : x ^ 2 + y ^ 2 ≤ 1) : |g1 x y| ≤ Real.sqrt (1 - x ^ 2) := by
  have hrt : 0 ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_nonneg _
  have hg := abs_g0_le_two hxy
  calc
    |g1 x y| = (1 / 2 : ℝ) * Real.sqrt (1 - x ^ 2) * |g0 x y| := by
          rw [g1, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hrt]
    _ ≤ (1 / 2 : ℝ) * Real.sqrt (1 - x ^ 2) * 2 := by gcongr
    _ = Real.sqrt (1 - x ^ 2) := by ring

noncomputable def alpha (x y : ℝ) : ℝ := max 0 (y ^ 2 - (1 / 4 : ℝ) * (1 - x ^ 2) ^ 2)

noncomputable def beta (x y : ℝ) : ℝ := max 0 (1 - x ^ 2 - y ^ 2)

noncomputable def blend (x y : ℝ) : ℝ :=
  if alpha x y + beta x y = 0 then 0 else alpha x y / (alpha x y + beta x y)

lemma continuous_alpha : Continuous (fun p : ℝ × ℝ => alpha p.1 p.2) :=
  continuous_const.max ((continuous_snd.pow 2).sub
    (continuous_const.mul ((continuous_const.sub (continuous_fst.pow 2)).pow 2)))

lemma continuous_beta : Continuous (fun p : ℝ × ℝ => beta p.1 p.2) :=
  continuous_const.max ((continuous_const.sub (continuous_fst.pow 2)).sub (continuous_snd.pow 2))

lemma blend_nonneg (x y : ℝ) : 0 ≤ blend x y := by
  simp only [blend]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (le_max_left _ _) (add_nonneg (le_max_left _ _) (le_max_left _ _))

lemma blend_le_one (x y : ℝ) : blend x y ≤ 1 := by
  simp only [blend]
  split_ifs with h0
  · norm_num
  · have ha : 0 ≤ alpha x y := le_max_left _ _
    have hb : 0 ≤ beta x y := le_max_left _ _
    rw [div_le_one (lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h0))]
    linarith

noncomputable def fy (x y : ℝ) : ℝ := (1 - blend x y) * g1 x y + blend x y * y

lemma abs_fy_le {x y : ℝ} (hxy : x ^ 2 + y ^ 2 ≤ 1) : |fy x y| ≤ Real.sqrt (1 - x ^ 2) := by
  have hb0 : 0 ≤ blend x y := blend_nonneg x y
  have hb1 : blend x y ≤ 1 := blend_le_one x y
  have hg : |g1 x y| ≤ Real.sqrt (1 - x ^ 2) := abs_g1_le hxy
  have hy : |y| ≤ Real.sqrt (1 - x ^ 2) := by
    rw [Real.le_sqrt (abs_nonneg y) (by linarith [sq_nonneg y]), sq_abs]
    linarith
  calc
    |fy x y| ≤ |(1 - blend x y) * g1 x y| + |blend x y * y| := abs_add_le _ _
    _ = (1 - blend x y) * |g1 x y| + blend x y * |y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hb1), abs_of_nonneg hb0]
    _ ≤ (1 - blend x y) * Real.sqrt (1 - x ^ 2) + blend x y * Real.sqrt (1 - x ^ 2) := by
          gcongr
    _ = Real.sqrt (1 - x ^ 2) := by ring

lemma fy_mem_D2 {x y : ℝ} (hxy : x ^ 2 + y ^ 2 ≤ 1) : x ^ 2 + (fy x y) ^ 2 ≤ 1 := by
  have h1 : |fy x y| ≤ Real.sqrt (1 - x ^ 2) := abs_fy_le hxy
  have h2 : (fy x y) ^ 2 ≤ (Real.sqrt (1 - x ^ 2)) ^ 2 := by
    rw [← sq_abs (fy x y)]
    exact sq_le_sq' (by linarith [abs_nonneg (fy x y), Real.sqrt_nonneg (1 - x ^ 2)]) h1
  rw [Real.sq_sqrt (by linarith [sq_nonneg y])] at h2
  linarith

lemma alpha_pos_on_S2 {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) (hy : y ≠ 0) : 0 < alpha x y := by
  have h1x : 0 < 1 - x ^ 2 := by
    have : 0 < y ^ 2 := sq_pos_of_ne_zero hy
    linarith
  have h1x1 : 1 - x ^ 2 ≤ 1 := by linarith [sq_nonneg x]
  have hy2 : y ^ 2 = 1 - x ^ 2 := by linarith
  have hval : 0 < y ^ 2 - (1 / 4 : ℝ) * (1 - x ^ 2) ^ 2 := by
    rw [hy2]
    nlinarith
  exact lt_of_lt_of_le hval (le_max_right _ _)

lemma fy_on_S2 {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) : fy x y = y := by
  by_cases hy : y = 0
  · subst hy
    have h1x : 1 - x ^ 2 = 0 := by linarith
    simp [fy, g1, h1x]
  · have ha : 0 < alpha x y := alpha_pos_on_S2 hxy hy
    have hb : beta x y = 0 := by rw [beta, max_eq_left (by linarith)]
    have hab : alpha x y + beta x y ≠ 0 := by linarith
    have hbl : blend x y = 1 := by
      simp [blend, hb, ha.ne']
    simp [fy, hbl]

lemma continuous_fy_D2 : Continuous (fun p : D2 => fy (p.1 0) (p.1 1)) := by
  rw [continuous_iff_continuousAt]
  intro p0
  have hp0 : (p0.1 0) ^ 2 + (p0.1 1) ^ 2 ≤ 1 := (mem_D2_iff p0.1).1 p0.2
  by_cases hx1 : (p0.1 0) ^ 2 < 1
  · have hpos : 0 < alpha (p0.1 0) (p0.1 1) + beta (p0.1 0) (p0.1 1) := by
      have ha_nn : 0 ≤ alpha (p0.1 0) (p0.1 1) := le_max_left _ _
      have hb_nn : 0 ≤ beta (p0.1 0) (p0.1 1) := le_max_left _ _
      by_cases hb : 1 - (p0.1 0) ^ 2 - (p0.1 1) ^ 2 > 0
      · have hbp : 0 < beta (p0.1 0) (p0.1 1) := lt_of_lt_of_le hb (le_max_right _ _)
        linarith
      · have hs : (p0.1 0) ^ 2 + (p0.1 1) ^ 2 = 1 := by linarith
        have hy : p0.1 1 ≠ 0 := by
          intro hy0
          rw [hy0] at hs
          linarith
        have ha : 0 < alpha (p0.1 0) (p0.1 1) := alpha_pos_on_S2 hs hy
        linarith
    have hp0c : Continuous (fun p : D2 => p.1 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_subtype_val
    have hp1c : Continuous (fun p : D2 => p.1 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_subtype_val
    have hp_pair : Continuous (fun p : D2 => (p.1 0, p.1 1)) := hp0c.prodMk hp1c
    have hcont_blend : ContinuousAt (fun p : D2 => blend (p.1 0) (p.1 1)) p0 := by
      have ha_c : ContinuousAt (fun p : D2 => alpha (p.1 0) (p.1 1)) p0 :=
        (continuous_alpha.comp hp_pair).continuousAt
      have hb_c : ContinuousAt (fun p : D2 => beta (p.1 0) (p.1 1)) p0 :=
        (continuous_beta.comp hp_pair).continuousAt
      have hne : alpha (p0.1 0) (p0.1 1) + beta (p0.1 0) (p0.1 1) ≠ 0 := hpos.ne'
      have hev : ∀ᶠ p : D2 in nhds p0, alpha (p.1 0) (p.1 1) + beta (p.1 0) (p.1 1) ≠ 0 :=
        (ha_c.add hb_c).eventually_ne hne
      have hdiv : ContinuousAt (fun p : D2 =>
          alpha (p.1 0) (p.1 1) / (alpha (p.1 0) (p.1 1) + beta (p.1 0) (p.1 1))) p0 :=
        ha_c.div (ha_c.add hb_c) hne
      refine hdiv.congr_of_eventuallyEq ?_
      filter_upwards [hev] with p hp
      simp [blend, hp]
    have hg1_c : ContinuousAt (fun p : D2 => g1 (p.1 0) (p.1 1)) p0 :=
      (continuous_g1.comp hp_pair).continuousAt
    have hy_c : ContinuousAt (fun p : D2 => p.1 1) p0 := hp1c.continuousAt
    exact ((continuousAt_const.sub hcont_blend).mul hg1_c).add (hcont_blend.mul hy_c)
  · have hx1_eq : (p0.1 0) ^ 2 = 1 := by nlinarith [sq_nonneg (p0.1 1)]
    have hfy0 : fy (p0.1 0) (p0.1 1) = 0 := by
      have hle := abs_fy_le hp0
      have h0 : 1 - (p0.1 0) ^ 2 = 0 := by linarith
      rw [h0, Real.sqrt_zero] at hle
      exact abs_nonpos_iff.1 hle
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hp0c : Continuous (fun p : D2 => p.1 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_subtype_val
    have hrt : ContinuousAt (fun p : D2 => Real.sqrt (1 - (p.1 0) ^ 2)) p0 := by
      refine Real.continuous_sqrt.continuousAt.comp ?_
      exact continuousAt_const.sub (hp0c.continuousAt.pow 2)
    have hrt0 : Real.sqrt (1 - (p0.1 0) ^ 2) = 0 := by
      have : 1 - (p0.1 0) ^ 2 = 0 := by linarith
      rw [this, Real.sqrt_zero]
    obtain ⟨δ, hδ, hrtδ⟩ := Metric.continuousAt_iff.1 hrt ε hε
    refine ⟨δ, hδ, fun {p} hp => ?_⟩
    rw [Real.dist_eq, hfy0, sub_zero]
    have h1 := abs_fy_le ((mem_D2_iff p.1).1 p.2)
    have h2 := hrtδ hp
    rw [Real.dist_eq, hrt0, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h2
    exact lt_of_le_of_lt h1 h2

lemma eq_sineCurve_of_fy_eq_zero {x y : ℝ} (hxy : x ^ 2 + y ^ 2 ≤ 1)
    (hfy : fy x y = 0) (hx0 : 0 < x) (hx1 : x < 1) : y = sineCurve x := by
  have h1x : 0 < 1 - x ^ 2 := by nlinarith
  have hrt : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.2 h1x
  have hax : |x| = x := abs_of_pos hx0
  have hle : |y| ≤ (1 / 2 : ℝ) * (1 - x ^ 2) := by
    by_contra! hgt
    rcases le_or_gt 0 y with hy | hy
    · have hypos : (1 / 2 : ℝ) * (1 - x ^ 2) < y := by rwa [abs_of_nonneg hy] at hgt
      have hys : sineCurve x < y := lt_of_le_of_lt (le_trans (le_abs_self _) (abs_sineCurve_le (by linarith))) hypos
      have hg0 : 0 < g0 x y := by
        have h1 : 0 < |x| * (y - sineCurve x) := mul_pos (by positivity) (sub_pos.2 hys)
        have h2 : 0 ≤ y - clamp y := sub_clamp_nonneg_of_nonneg hy
        linarith [show g0 x y = |x| * (y - sineCurve x) + (y - clamp y) from rfl]
      have hg1 : 0 < g1 x y := mul_pos (by positivity) hg0
      have hb0 : 0 ≤ blend x y := blend_nonneg x y
      have hb1 : blend x y ≤ 1 := blend_le_one x y
      have hpos : 0 < fy x y := by
        by_cases hbe : blend x y = 1
        · simp [fy, hbe]; linarith
        · have h1b : 0 < 1 - blend x y := sub_pos.2 (lt_of_le_of_ne hb1 hbe)
          have t1 : 0 < (1 - blend x y) * g1 x y := mul_pos h1b hg1
          have t2 : 0 ≤ blend x y * y := mul_nonneg hb0 hy
          linarith [show fy x y = (1 - blend x y) * g1 x y + blend x y * y from rfl]
      linarith
    · have hyneg : y < -(1 / 2 : ℝ) * (1 - x ^ 2) := by
        have := hgt
        rw [abs_of_neg hy] at this
        linarith
      have hys : y < sineCurve x := by
        have := abs_sineCurve_le (by nlinarith : x ^ 2 ≤ 1)
        linarith [(abs_le.1 this).1]
      have hg0 : g0 x y < 0 := by
        have h1 : |x| * (y - sineCurve x) < 0 := mul_neg_of_pos_of_neg (by positivity) (sub_neg.2 hys)
        have h2 : y - clamp y ≤ 0 := sub_clamp_nonpos_of_nonpos hy.le
        linarith [show g0 x y = |x| * (y - sineCurve x) + (y - clamp y) from rfl]
      have hg1 : g1 x y < 0 := mul_neg_of_pos_of_neg (by positivity) hg0
      have hb0 : 0 ≤ blend x y := blend_nonneg x y
      have hb1 : blend x y ≤ 1 := blend_le_one x y
      have hneg : fy x y < 0 := by
        by_cases hbe : blend x y = 1
        · simp [fy, hbe]; exact hy
        · have h1b : 0 < 1 - blend x y := sub_pos.2 (lt_of_le_of_ne hb1 hbe)
          have t1 : (1 - blend x y) * g1 x y < 0 := mul_neg_of_pos_of_neg h1b hg1
          have t2 : blend x y * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb0 hy.le
          linarith [show fy x y = (1 - blend x y) * g1 x y + blend x y * y from rfl]
      linarith
  have ha0 : alpha x y = 0 := by
    have hsq : |y| ^ 2 ≤ ((1 / 2 : ℝ) * (1 - x ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hle 2
    have hy2 : y ^ 2 ≤ (1 / 4 : ℝ) * (1 - x ^ 2) ^ 2 := by
      rw [sq_abs] at hsq
      linarith
    rw [alpha, max_eq_left (by linarith)]
  have hbl0 : blend x y = 0 := by simp [blend, ha0]
  have hy_half : |y| ≤ 1 / 2 := by
    have : (1 / 2 : ℝ) * (1 - x ^ 2) ≤ 1 / 2 := by nlinarith [sq_nonneg x]
    linarith
  have hcl : y - clamp y = 0 := sub_clamp_eq_zero hy_half
  rw [fy, hbl0] at hfy
  simp only [sub_zero, one_mul, zero_mul, add_zero, g1, g0, hcl] at hfy
  have hmul : (1 / 2 : ℝ) * Real.sqrt (1 - x ^ 2) * |x| ≠ 0 := by positivity
  have hzero : y - sineCurve x = 0 := by
    have : ((1 / 2 : ℝ) * Real.sqrt (1 - x ^ 2) * |x|) * (y - sineCurve x) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hmul
  linarith

noncomputable def fCounter (p : D2) : D2 :=
  ⟨mkE2 (p.1 0) (fy (p.1 0) (p.1 1)),
    (mem_D2_iff _).2 (by
      rw [mkE2_zero, mkE2_one]
      exact fy_mem_D2 ((mem_D2_iff p.1).1 p.2))⟩

lemma continuous_fCounter : Continuous fCounter := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_mkE2 ?_ continuous_fy_D2
  exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_subtype_val

lemma fCounter_sphere (p : D2) (hp : p.1 ∈ Metric.sphere (0 : E2) 1) : fCounter p = p := by
  ext i
  fin_cases i
  · rfl
  · change fy (p.1 0) (p.1 1) = p.1 1
    exact fy_on_S2 ((mem_S2_iff p.1).1 hp)

def Cset : Set D2 := {p : D2 | p.1 1 = 0}

noncomputable def pathSeg (t : ℝ) : Cset :=
  let u := max (-1 : ℝ) (min 1 t)
  ⟨⟨mkE2 u 0, (mem_D2_iff _).2 (by
      rw [mkE2_zero, mkE2_one]
      have hu : -1 ≤ u ∧ u ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      nlinarith)⟩,
    by simp [Cset, mkE2_one]⟩

lemma continuous_pathSeg : Continuous pathSeg := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  exact continuous_mkE2 (continuous_const.max (continuous_const.min continuous_id)) continuous_const

end OMA.Mo82357

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82357.main) := fun h => by
  obtain ⟨g, hg_cont, hg_bnd⟩ :=
    h 2 OMA.Mo82357.fCounter OMA.Mo82357.continuous_fCounter OMA.Mo82357.fCounter_sphere OMA.Mo82357.Cset
  let γ : ℝ → OMA.Mo82357.E2 := fun t => ((g (OMA.Mo82357.pathSeg t)).1 : OMA.Mo82357.D2).1
  have hγ_cont : Continuous γ :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (hg_cont.comp OMA.Mo82357.continuous_pathSeg))
  let γ1 : ℝ → ℝ := fun t => γ t 0
  let γ2 : ℝ → ℝ := fun t => γ t 1
  have hγ1_cont : Continuous γ1 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp hγ_cont
  have hγ2_cont : Continuous γ2 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp hγ_cont
  have hmem_D2 : ∀ t, (γ1 t) ^ 2 + (γ2 t) ^ 2 ≤ 1 := fun t =>
    (OMA.Mo82357.mem_D2_iff (γ t)).1 ((g (OMA.Mo82357.pathSeg t)).1).2
  have hfy_zero : ∀ t, OMA.Mo82357.fy (γ1 t) (γ2 t) = 0 := fun t => by
    have hf : OMA.Mo82357.fCounter ((g (OMA.Mo82357.pathSeg t)).1) ∈ OMA.Mo82357.Cset :=
      (g (OMA.Mo82357.pathSeg t)).2
    simpa [OMA.Mo82357.Cset, OMA.Mo82357.fCounter, OMA.Mo82357.mkE2_one, γ1, γ2, γ] using hf
  have hγ_neg1 : γ (-1) = OMA.Mo82357.mkE2 (-1) 0 := by
    have hs : (OMA.Mo82357.pathSeg (-1)).1.1 ∈ Metric.sphere (0 : OMA.Mo82357.E2) 1 := by
      rw [OMA.Mo82357.mem_S2_iff]
      simp [OMA.Mo82357.pathSeg, OMA.Mo82357.mkE2_zero, OMA.Mo82357.mkE2_one]
    have heq := hg_bnd (OMA.Mo82357.pathSeg (-1)) hs
    have hval := congrArg Subtype.val heq
    simpa [γ, OMA.Mo82357.pathSeg] using hval
  have hγ_pos1 : γ 1 = OMA.Mo82357.mkE2 1 0 := by
    have hs : (OMA.Mo82357.pathSeg 1).1.1 ∈ Metric.sphere (0 : OMA.Mo82357.E2) 1 := by
      rw [OMA.Mo82357.mem_S2_iff]
      simp [OMA.Mo82357.pathSeg, OMA.Mo82357.mkE2_zero, OMA.Mo82357.mkE2_one]
    have heq := hg_bnd (OMA.Mo82357.pathSeg 1) hs
    have hval := congrArg Subtype.val heq
    simpa [γ, OMA.Mo82357.pathSeg] using hval
  have hγ1_neg1 : γ1 (-1) = -1 := by simp [γ1, hγ_neg1, OMA.Mo82357.mkE2_zero]
  have hγ1_pos1 : γ1 1 = 1 := by simp [γ1, hγ_pos1, OMA.Mo82357.mkE2_zero]
  let T : Set ℝ := Set.Icc (-1 : ℝ) 1 ∩ γ1 ⁻¹' {0}
  have hT_compact : IsCompact T :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hγ1_cont)
  have hT_ne : T.Nonempty := by
    have h0 : (0 : ℝ) ∈ Set.Icc (γ1 (-1)) (γ1 1) := by
      rw [hγ1_neg1, hγ1_pos1]; constructor <;> norm_num
    obtain ⟨t, ht1, ht2⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hγ1_cont.continuousOn h0
    exact ⟨t, ht1, ht2⟩
  obtain ⟨t0, ht0_mem, ht0_max⟩ := hT_compact.exists_isMaxOn hT_ne continuous_id.continuousOn
  have ht0_icc : t0 ∈ Set.Icc (-1 : ℝ) 1 := ht0_mem.1
  have hγ1_t0 : γ1 t0 = 0 := ht0_mem.2
  have ht0_lt1 : t0 < 1 := by
    refine lt_of_le_of_ne ht0_icc.2 ?_
    intro heq
    rw [heq, hγ1_pos1] at hγ1_t0
    norm_num at hγ1_t0
  have hγ1_pos_after : ∀ t ∈ Set.Ioc t0 1, 0 < γ1 t := by
    intro t ⟨ht0_lt, ht_le1⟩
    by_contra! hle
    have h0 : (0 : ℝ) ∈ Set.Icc (γ1 t) (γ1 1) := by
      rw [hγ1_pos1]; exact ⟨hle, by norm_num⟩
    obtain ⟨t', ht'_icc, ht'_zero⟩ :=
      intermediate_value_Icc ht_le1 hγ1_cont.continuousOn h0
    have ht'_T : t' ∈ T := ⟨⟨by linarith [ht0_icc.1, ht0_lt, ht'_icc.1], ht'_icc.2⟩, ht'_zero⟩
    have ht'_le : t' ≤ t0 := ht0_max ht'_T
    linarith [ht'_icc.1]
  obtain ⟨δ, hδ_pos, hδ_cont⟩ :=
    Metric.continuousAt_iff.1 hγ2_cont.continuousAt (1 / 4 : ℝ) (by norm_num)
  let r : ℝ := min (δ / 2) ((1 - t0) / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos (sub_pos.2 ht0_lt1))
  have hr_le1 : t0 + r ≤ 1 := by
    have : r ≤ (1 - t0) / 2 := min_le_right _ _
    linarith
  have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hε_pos : 0 < γ1 (t0 + r) := hγ1_pos_after (t0 + r) ⟨by linarith, hr_le1⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / γ1 (t0 + r))
  have hN_pos : (0 : ℝ) < N := lt_trans (div_pos one_pos hε_pos) hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by
    by_contra! h
    have : N = 0 := Nat.lt_one_iff.1 h
    subst this
    simp at hN_pos)
  let xPlus : ℝ := 1 / (2 * (N : ℝ) + 1 / 2)
  let xMinus : ℝ := 1 / (2 * (N : ℝ) + 3 / 2)
  have hxPlus_pos : 0 < xPlus := by positivity
  have hxMinus_pos : 0 < xMinus := by positivity
  have hxPlus_lt_half : xPlus < 1 / 2 := by
    dsimp [xPlus]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hxMinus_lt_half : xMinus < 1 / 2 := by
    dsimp [xMinus]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hxPlus_lt_eps : xPlus < γ1 (t0 + r) := by
    have h1 : (1 : ℝ) / N < γ1 (t0 + r) := (div_lt_iff₀ hε_pos).1 hN |> fun h => (div_lt_iff₀ hN_pos).2 (by linarith)
    have h2 : xPlus < 1 / N := by
      dsimp [xPlus]
      rw [div_lt_div_iff₀ (by positivity) hN_pos]
      linarith
    exact lt_trans h2 h1
  have hxMinus_lt_eps : xMinus < γ1 (t0 + r) := by
    have h1 : xMinus < xPlus := by
      dsimp [xMinus, xPlus]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact lt_trans h1 hxPlus_lt_eps
  have hIcc_Plus : xPlus ∈ Set.Icc (γ1 t0) (γ1 (t0 + r)) := by
    rw [hγ1_t0]; exact ⟨hxPlus_pos.le, hxPlus_lt_eps.le⟩
  have hIcc_Minus : xMinus ∈ Set.Icc (γ1 t0) (γ1 (t0 + r)) := by
    rw [hγ1_t0]; exact ⟨hxMinus_pos.le, hxMinus_lt_eps.le⟩
  obtain ⟨tPlus, htPlus_icc, htPlus_eq⟩ :=
    intermediate_value_Icc (by linarith : t0 ≤ t0 + r) hγ1_cont.continuousOn hIcc_Plus
  obtain ⟨tMinus, htMinus_icc, htMinus_eq⟩ :=
    intermediate_value_Icc (by linarith : t0 ≤ t0 + r) hγ1_cont.continuousOn hIcc_Minus
  have hγ2_Plus_eq : γ2 tPlus = OMA.Mo82357.sineCurve xPlus := by
    rw [← htPlus_eq]
    exact OMA.Mo82357.eq_sineCurve_of_fy_eq_zero (hmem_D2 tPlus) (hfy_zero tPlus)
      (by linarith) (by linarith)
  have hγ2_Minus_eq : γ2 tMinus = OMA.Mo82357.sineCurve xMinus := by
    rw [← htMinus_eq]
    exact OMA.Mo82357.eq_sineCurve_of_fy_eq_zero (hmem_D2 tMinus) (hfy_zero tMinus)
      (by linarith) (by linarith)
  have hsin_Plus : Real.sin (Real.pi / xPlus) = 1 := by
    have heq : Real.pi / xPlus = Real.pi / 2 + (N : ℝ) * (2 * Real.pi) := by
      dsimp [xPlus]; field_simp; ring
    rw [heq, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hsin_Minus : Real.sin (Real.pi / xMinus) = -1 := by
    have heq : Real.pi / xMinus = (Real.pi / 2 + Real.pi) + (N : ℝ) * (2 * Real.pi) := by
      dsimp [xMinus]; field_simp; ring
    rw [heq, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
  have hγ2_Plus_lb : (3 / 8 : ℝ) ≤ γ2 tPlus := by
    rw [hγ2_Plus_eq]
    simp only [OMA.Mo82357.sineCurve, hxPlus_pos.ne', ↓reduceIte, hsin_Plus, mul_one]
    nlinarith
  have hγ2_Minus_ub : γ2 tMinus ≤ -(3 / 8 : ℝ) := by
    rw [hγ2_Minus_eq]
    simp only [OMA.Mo82357.sineCurve, hxMinus_pos.ne', ↓reduceIte, hsin_Minus]
    nlinarith
  have hdist_Plus : |γ2 tPlus - γ2 t0| < 1 / 4 := by
    have hdt : dist tPlus t0 < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 htPlus_icc.1)]
      linarith [htPlus_icc.2]
    simpa [Real.dist_eq] using hδ_cont hdt
  have hdist_Minus : |γ2 tMinus - γ2 t0| < 1 / 4 := by
    have hdt : dist tMinus t0 < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 htMinus_icc.1)]
      linarith [htMinus_icc.2]
    simpa [Real.dist_eq] using hδ_cont hdt
  have h1 := (abs_lt.1 hdist_Plus).2
  have h2 := (abs_lt.1 hdist_Minus).1
  linarith
