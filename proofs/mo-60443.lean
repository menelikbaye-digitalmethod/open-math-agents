import OMAStatements.S_mo_60443
import Mathlib

open MeasureTheory

private theorem integrable_exp_neg_abs : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Set.Iic 0) := by
    refine (integrableOn_exp_Iic 0).congr_fun (fun x hx => ?_) measurableSet_Iic
    simp only [Set.mem_Iic] at hx
    rw [abs_of_nonpos hx, neg_neg]
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Set.Ioi 0) := by
    refine (exp_neg_integrableOn_Ioi 0 one_pos).congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [Set.mem_Ioi] at hx
    rw [abs_of_pos hx]; ring_nf
  have := h1.union h2
  rw [Set.Iic_union_Ioi, integrableOn_univ] at this
  exact this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_60443.main) := by
  intro h
  obtain ⟨C, hC, hmain⟩ := h 1 one_pos 1 one_pos
  set ε : ℝ := min (1 / 4) (Real.exp (-2) / (16 * C)) with hε
  have hεpos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε14 : ε ≤ 1 / 4 := min_le_left _ _
  have hεC : ε ≤ Real.exp (-2) / (16 * C) := min_le_right _ _
  set p : ℝ := 1 - 2 * ε with hp
  set q : ℝ := 1 - ε with hq
  let s : ℝ → ℝ := fun t => Real.exp (-|t - q|) - Real.exp (-(ε + |t - p|))
  have hs_eq : ∀ t : ℝ, (∑ i : Fin 2, (![-Real.exp (-ε), 1] : Fin 2 → ℝ) i *
      Real.exp (-1 * |t - (![p, q] : Fin 2 → ℝ) i|)) = s t := by
    intro t
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, s]
    rw [neg_mul, ← Real.exp_add]
    ring_nf
  have hmono : StrictMono (![p, q] : Fin 2 → ℝ) := by
    refine Fin.strictMono_iff_lt_succ.2 (fun i => ?_)
    fin_cases i
    simp [hp, hq]; linarith
  have hrange : ∀ i, -1 < (![p, q] : Fin 2 → ℝ) i ∧ (![p, q] : Fin 2 → ℝ) i < 1 := by
    intro i; fin_cases i <;> simp [hp, hq] <;> constructor <;> linarith
  have key := hmain 2 ![-Real.exp (-ε), 1] ![p, q] hmono hrange
  simp only [hs_eq] at key
  -- pointwise facts
  have hpq : q - p = ε := by rw [hp, hq]; ring
  have hs_nonneg_le : ∀ t, 0 ≤ s t ∧ s t ≤ Real.exp (-|t - q|) * (1 - Real.exp (-2 * ε)) := by
    intro t
    have h1 : |t - p| ≤ |t - q| + ε := by
      calc |t - p| = |(t - q) + (q - p)| := by ring_nf
        _ ≤ |t - q| + |q - p| := abs_add_le _ _
        _ = |t - q| + ε := by rw [hpq, abs_of_pos hεpos]
    have h2 : |t - q| ≤ |t - p| + ε := by
      calc |t - q| = |(t - p) - (q - p)| := by ring_nf
        _ ≤ |t - p| + |q - p| := abs_sub _ _
        _ = |t - p| + ε := by rw [hpq, abs_of_pos hεpos]
    constructor
    · simp only [s, sub_nonneg]
      exact Real.exp_le_exp.2 (by linarith)
    · simp only [s]
      have : Real.exp (-|t - q|) * (1 - Real.exp (-2 * ε)) =
          Real.exp (-|t - q|) - Real.exp (-|t - q| + -2 * ε) := by
        rw [Real.exp_add]; ring
      rw [this]
      have := Real.exp_le_exp.2 (show -|t - q| + -2 * ε ≤ -(ε + |t - p|) by linarith)
      linarith
  have hs_zero : ∀ t ≤ p, s t = 0 := by
    intro t ht
    simp only [s]
    rw [abs_of_nonpos (by linarith : t - q ≤ 0), abs_of_nonpos (by linarith : t - p ≤ 0),
      sub_eq_zero]
    congr 1; rw [hp, hq]; ring
  have hs_on_right : ∀ t, q ≤ t → s t = Real.exp (-(t - q)) * (1 - Real.exp (-2 * ε)) := by
    intro t ht
    simp only [s]
    rw [abs_of_nonneg (by linarith : 0 ≤ t - q), abs_of_nonneg (by linarith : 0 ≤ t - p),
      mul_sub, mul_one, ← Real.exp_add]
    congr 2; rw [hp, hq]; ring
  have hgap_lo : ε ≤ 1 - Real.exp (-2 * ε) := by
    have h := Real.add_one_le_exp (2 * ε)
    have hmul : Real.exp (-2 * ε) * Real.exp (2 * ε) = 1 := by rw [← Real.exp_add]; simp
    have hE := Real.exp_pos (2 * ε)
    have hy := Real.exp_pos (-2 * ε)
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - ε by linarith) (show 0 ≤ Real.exp (2 * ε) - 1 - 2 * ε by linarith)]
  have hgap_hi : 1 - Real.exp (-2 * ε) ≤ 2 * ε := by
    have := Real.add_one_le_exp (-2 * ε); linarith
  have hcont : Continuous s := by
    simp only [s]; fun_prop
  -- integrability on ℝ
  have hint : Integrable (fun t => s t ^ 2) := by
    refine Integrable.mono' ((integrable_exp_neg_abs.comp_sub_right q)) (hcont.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    obtain ⟨h0, h1⟩ := hs_nonneg_le t
    have he : Real.exp (-|t - q|) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
    have hepos := Real.exp_pos (-|t - q|)
    have hg0 : 0 ≤ 1 - Real.exp (-2 * ε) := by linarith
    have hg1 : 1 - Real.exp (-2 * ε) ≤ 1 := by linarith [Real.exp_pos (-2 * ε)]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : s t ≤ Real.exp (-|t - q|) := le_trans h1 (by nlinarith)
    nlinarith
  -- lower bound on the whole line
  have hlow : Real.exp (-2) * ε ^ 2 ≤ ∫ t, s t ^ 2 := by
    refine le_trans ?_ (setIntegral_le_integral (s := Set.Icc q (q + 1)) hint
      (Filter.Eventually.of_forall fun t => sq_nonneg _))
    have hpt : ∀ t ∈ Set.Icc q (q + 1), Real.exp (-2) * ε ^ 2 ≤ s t ^ 2 := by
      intro t ht
      rw [hs_on_right t ht.1]
      have h1 : Real.exp (-1) ≤ Real.exp (-(t - q)) := Real.exp_le_exp.2 (by linarith [ht.2])
      have h2 : Real.exp (-2) = Real.exp (-1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2, mul_pow]
      have := Real.exp_pos (-1)
      gcongr
    calc Real.exp (-2) * ε ^ 2 = ∫ t in Set.Icc q (q + 1), Real.exp (-2) * ε ^ 2 := by
          rw [setIntegral_const]; simp [Measure.real, Real.volume_Icc]
      _ ≤ ∫ t in Set.Icc q (q + 1), s t ^ 2 :=
          setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn measurableSet_Icc hpt
  -- upper bound on [-1, 1]
  have hup : ∫ t in (-1 : ℝ)..1, s t ^ 2 ≤ 8 * ε ^ 3 := by
    have hii : ∀ a b : ℝ, IntervalIntegrable (fun t => s t ^ 2) volume a b :=
      fun a b => (hcont.pow 2).intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii (-1) p) (hii p 1)]
    have hz : ∫ t in (-1 : ℝ)..p, s t ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        simp [hs_zero t ht.2]
    rw [hz, zero_add]
    have hb : ∫ t in p..1, s t ^ 2 ≤ ∫ t in p..1, (2 * ε) ^ 2 := by
      apply intervalIntegral.integral_mono_on (by linarith) (hii p 1) intervalIntegrable_const
      intro t _
      obtain ⟨h0, h1⟩ := hs_nonneg_le t
      have he : Real.exp (-|t - q|) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
      have hg0 : 0 ≤ 1 - Real.exp (-2 * ε) := by linarith
      have : s t ≤ 2 * ε := by nlinarith
      nlinarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hb
    have : 1 - p = 2 * ε := by rw [hp]; ring
    rw [this] at hb
    nlinarith
  have hfin : Real.exp (-2) * ε ^ 2 ≤ C * (8 * ε ^ 3) :=
    le_trans hlow (le_trans key (mul_le_mul_of_nonneg_left hup hC.le))
  have h16 : 16 * C * ε ≤ Real.exp (-2) := by
    rw [le_div_iff₀ (by positivity)] at hεC; linarith
  have he2 := Real.exp_pos (-2)
  nlinarith [pow_pos hεpos 2, pow_pos hεpos 3]
