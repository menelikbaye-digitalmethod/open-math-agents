import OMAStatements.S_mo_72473

/-!
Write `g a x = max (f x - a) 0 - c * max (a - f x) 0`, so that `balance a = ∫ g a`.

* For `a ≤ b` one has pointwise `min 1 c * (b - a) ≤ g a x - g b x ≤ max 1 c * (b - a)`.
  Hence the balance is Lipschitz, strictly decreasing, nonpositive far to the right and
  nonnegative far to the left: it has exactly one zero.
* `g a x = w x * (f x - a)` where `w` is the weight of the set `{f < a}`, and for any set `s`
  the product `weight c s x * (f x - a)` is at least `g a x` when `1 ≤ c` and at most `g a x`
  when `c ≤ 1`. Since the weighted mean of `s` is `a + (∫ weight c s * (f - a)) / ∫ weight c s`,
  a zero `a` of the balance is the least (resp. greatest) weighted mean, attained at `{f < a}`.
-/

open MeasureTheory Set
open OMA.S_mo_72473

namespace MO72473

variable {X : Type} {f : X → ℝ} {c : ℝ}

/-- The integrand of the balance. -/
def g (f : X → ℝ) (c a : ℝ) (x : X) : ℝ := max (f x - a) 0 - c * max (a - f x) 0

theorem g_eq_of_le {a : ℝ} {x : X} (h : a ≤ f x) : g f c a x = f x - a := by
  unfold g
  rw [max_eq_left (by linarith), max_eq_right (by linarith)]
  ring

theorem g_eq_of_lt {a : ℝ} {x : X} (h : f x < a) : g f c a x = c * (f x - a) := by
  unfold g
  rw [max_eq_right (by linarith), max_eq_left (by linarith)]
  ring

theorem g_diff {a b : ℝ} (h : a ≤ b) (x : X) :
    min 1 c * (b - a) ≤ g f c a x - g f c b x ∧
      g f c a x - g f c b x ≤ max 1 c * (b - a) := by
  have m1 : min 1 c ≤ 1 := min_le_left _ _
  have m2 : min 1 c ≤ c := min_le_right _ _
  have M1 : 1 ≤ max 1 c := le_max_left _ _
  have M2 : c ≤ max 1 c := le_max_right _ _
  have hd : 0 ≤ b - a := by linarith
  rcases lt_or_ge (f x) a with h1 | h1
  · rw [g_eq_of_lt h1, g_eq_of_lt (lt_of_lt_of_le h1 h)]
    constructor
    · nlinarith [mul_nonneg hd (sub_nonneg.mpr m2)]
    · nlinarith [mul_nonneg hd (sub_nonneg.mpr M2)]
  · rcases lt_or_ge (f x) b with h2 | h2
    · rw [g_eq_of_le h1, g_eq_of_lt h2]
      have t0 : 0 ≤ f x - a := by linarith
      have t1 : 0 ≤ b - f x := by linarith
      constructor
      · nlinarith [mul_nonneg t0 (sub_nonneg.mpr m1), mul_nonneg t1 (sub_nonneg.mpr m2)]
      · nlinarith [mul_nonneg t0 (sub_nonneg.mpr M1), mul_nonneg t1 (sub_nonneg.mpr M2)]
    · rw [g_eq_of_le h1, g_eq_of_le h2]
      constructor
      · nlinarith [mul_nonneg hd (sub_nonneg.mpr m1)]
      · nlinarith [mul_nonneg hd (sub_nonneg.mpr M1)]

theorem weight_of_mem {s : Set X} {x : X} (h : x ∈ s) : weight c s x = c := by
  unfold weight
  rw [if_pos h]

theorem weight_of_not_mem {s : Set X} {x : X} (h : x ∉ s) : weight c s x = 1 := by
  unfold weight
  rw [if_neg h]

theorem weight_pos (hc : 0 < c) (s : Set X) (x : X) : 0 < weight c s x := by
  by_cases hx : x ∈ s
  · rw [weight_of_mem hx]
    exact hc
  · rw [weight_of_not_mem hx]
    exact one_pos

theorem weight_ge (s : Set X) (x : X) : min 1 c ≤ weight c s x := by
  by_cases hx : x ∈ s
  · rw [weight_of_mem hx]
    exact min_le_right _ _
  · rw [weight_of_not_mem hx]
    exact min_le_left _ _

theorem weight_le (s : Set X) (x : X) : weight c s x ≤ max 1 c := by
  by_cases hx : x ∈ s
  · rw [weight_of_mem hx]
    exact le_max_right _ _
  · rw [weight_of_not_mem hx]
    exact le_max_left _ _

theorem star_eq (a : ℝ) (x : X) : weight c {x | f x < a} x * (f x - a) = g f c a x := by
  rcases lt_or_ge (f x) a with h | h
  · rw [g_eq_of_lt h, weight_of_mem (show x ∈ {x | f x < a} from h)]
  · rw [g_eq_of_le h, weight_of_not_mem (show x ∉ {x | f x < a} from not_lt.mpr h), one_mul]

theorem ge_g (hc1 : 1 ≤ c) (s : Set X) (a : ℝ) (x : X) :
    g f c a x ≤ weight c s x * (f x - a) := by
  have hw1 : 1 ≤ weight c s x := by
    have := weight_ge (c := c) s x
    rwa [min_eq_left hc1] at this
  have hw2 : weight c s x ≤ c := by
    have := weight_le (c := c) s x
    rwa [max_eq_right hc1] at this
  rcases lt_or_ge (f x) a with h | h
  · rw [g_eq_of_lt h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hw2) (sub_nonneg.mpr h.le)]
  · rw [g_eq_of_le h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr h)]

theorem le_g (hc1 : c ≤ 1) (s : Set X) (a : ℝ) (x : X) :
    weight c s x * (f x - a) ≤ g f c a x := by
  have hw1 : c ≤ weight c s x := by
    have := weight_ge (c := c) s x
    rwa [min_eq_right hc1] at this
  have hw2 : weight c s x ≤ 1 := by
    have := weight_le (c := c) s x
    rwa [max_eq_left hc1] at this
  rcases lt_or_ge (f x) a with h | h
  · rw [g_eq_of_lt h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr h.le)]
  · rw [g_eq_of_le h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hw2) (sub_nonneg.mpr h)]

variable [MeasurableSpace X] {μ : Measure X}

theorem balance_eq (a : ℝ) : balance μ f c a = ∫ x, g f c a x ∂μ := rfl

theorem weight_meas {s : Set X} (hs : MeasurableSet s) : Measurable (weight c s) := by
  classical
  have h : weight c s = fun x => if x ∈ s then c else 1 := by
    funext x
    by_cases hx : x ∈ s
    · rw [weight_of_mem hx, if_pos hx]
    · rw [weight_of_not_mem hx, if_neg hx]
  rw [h]
  exact Measurable.ite hs measurable_const measurable_const

theorem weight_mul_integrable (hc : 0 < c) {s : Set X} (hs : MeasurableSet s) {h : X → ℝ}
    (hh : Integrable h μ) : Integrable (fun x => weight c s x * h x) μ := by
  refine Integrable.mono' (hh.norm.const_mul (max 1 c))
    ((weight_meas hs).aestronglyMeasurable.mul hh.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (weight_pos hc s x)]
  exact mul_le_mul_of_nonneg_right (weight_le s x) (norm_nonneg _)

variable [IsProbabilityMeasure μ]

theorem g_integrable (hf : Integrable f μ) (a : ℝ) : Integrable (g f c a) μ := by
  have h1 : Integrable (fun x => max (f x - a) 0) μ := (hf.sub (integrable_const a)).pos_part
  have h2 : Integrable (fun x => max (a - f x) 0) μ := ((integrable_const a).sub hf).pos_part
  exact h1.sub (h2.const_mul c)

theorem balance_diff (hf : Integrable f μ) {a b : ℝ} (h : a ≤ b) :
    min 1 c * (b - a) ≤ balance μ f c a - balance μ f c b ∧
      balance μ f c a - balance μ f c b ≤ max 1 c * (b - a) := by
  rw [balance_eq, balance_eq, ← integral_sub (g_integrable hf a) (g_integrable hf b)]
  have e : ∀ r : ℝ, ∫ _x : X, r ∂μ = r := fun r => by simp
  constructor
  · have h1 := integral_mono (integrable_const (min 1 c * (b - a)))
      ((g_integrable hf a).sub (g_integrable hf b)) (fun x => (g_diff h x).1)
    rw [e] at h1
    exact h1
  · have h1 := integral_mono ((g_integrable hf a).sub (g_integrable hf b))
      (integrable_const (max 1 c * (b - a))) (fun x => (g_diff h x).2)
    rw [e] at h1
    exact h1

theorem weight_integrable (hc : 0 < c) {s : Set X} (hs : MeasurableSet s) :
    Integrable (weight c s) μ := by
  refine Integrable.mono' (integrable_const (max 1 c)) (weight_meas hs).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (weight_pos hc s x)]
  exact weight_le s x

theorem W_pos (hc : 0 < c) {s : Set X} (hs : MeasurableSet s) : 0 < ∫ x, weight c s x ∂μ := by
  have h1 := integral_mono (integrable_const (min 1 c)) (weight_integrable (μ := μ) hc hs)
    (fun x => weight_ge s x)
  have e : ∫ _x : X, min 1 c ∂μ = min 1 c := by simp
  rw [e] at h1
  exact lt_of_lt_of_le (lt_min one_pos hc) h1

theorem sub_integrable (hf : Integrable f μ) (a : ℝ) : Integrable (fun x => f x - a) μ :=
  hf.sub (integrable_const a)

theorem mean_eq (hc : 0 < c) (hf : Integrable f μ) {s : Set X} (hs : MeasurableSet s) (a : ℝ) :
    weightedMean μ f c s
      = (∫ x, weight c s x * (f x - a) ∂μ) / (∫ x, weight c s x ∂μ) + a := by
  have hW := W_pos (μ := μ) hc hs
  have e : ∫ x, weight c s x * (f x - a) ∂μ
      = (∫ x, weight c s x * f x ∂μ) - a * ∫ x, weight c s x ∂μ := by
    rw [← integral_const_mul, ← integral_sub (weight_mul_integrable hc hs hf)
      ((weight_integrable hc hs).const_mul a)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  unfold weightedMean
  rw [e, sub_div, mul_div_assoc, div_self hW.ne', mul_one, sub_add_cancel]

end MO72473

open MO72473 in
theorem OMA.solution : type_of% @OMA.S_mo_72473.main := by
  intro X _ μ _ f c hfm hf hc
  have hm : 0 < min 1 c := lt_min one_pos hc
  have hanti : ∀ a b, a < b → balance μ f c b < balance μ f c a := by
    intro a b h
    have h1 := (balance_diff (μ := μ) (c := c) hf h.le).1
    nlinarith [mul_pos hm (sub_pos.mpr h)]
  have hcont : Continuous (balance μ f c) := by
    have hL : LipschitzWith (Real.toNNReal (max 1 c)) (balance μ f c) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (le_trans zero_le_one (le_max_left _ _))]
      rcases le_total a b with h | h
      · have h1 := balance_diff (μ := μ) (c := c) hf h
        rw [abs_of_nonneg (by nlinarith [h1.1, mul_nonneg hm.le (sub_nonneg.mpr h)]),
          abs_of_nonpos (by linarith)]
        linarith [h1.2]
      · have h1 := balance_diff (μ := μ) (c := c) hf h
        rw [abs_of_nonpos (by nlinarith [h1.1, mul_nonneg hm.le (sub_nonneg.mpr h)]),
          abs_of_nonneg (by linarith)]
        linarith [h1.2]
    exact hL.continuous
  have hex : ∃ a, balance μ f c a = 0 := by
    have hq : 0 ≤ |balance μ f c 0| / min 1 c := by positivity
    have e : min 1 c * (|balance μ f c 0| / min 1 c) = |balance μ f c 0| := by field_simp
    have h1 : ∃ a, balance μ f c a ≤ 0 := by
      refine ⟨|balance μ f c 0| / min 1 c, ?_⟩
      have h := (balance_diff (μ := μ) (c := c) hf hq).1
      rw [sub_zero, e] at h
      linarith [le_abs_self (balance μ f c 0)]
    have h2 : ∃ a, 0 ≤ balance μ f c a := by
      refine ⟨-(|balance μ f c 0| / min 1 c), ?_⟩
      have h := (balance_diff (μ := μ) (c := c) hf (neg_nonpos.mpr hq)).1
      rw [zero_sub, neg_neg, e] at h
      linarith [neg_abs_le (balance μ f c 0)]
    exact mem_range_of_exists_le_of_exists_ge hcont h1 h2
  refine ⟨?_, fun a ha => ⟨fun hc1 => ⟨?_, ?_⟩, fun hc1 => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨a0, ha0⟩ := hex
    refine ⟨a0, ha0, fun b hb => ?_⟩
    rcases lt_trichotomy b a0 with h | h | h
    · have := hanti b a0 h
      rw [ha0, hb] at this
      exact absurd this (lt_irrefl 0)
    · exact h
    · have := hanti a0 b h
      rw [ha0, hb] at this
      exact absurd this (lt_irrefl 0)
  · refine ⟨{x | f x < a}, measurableSet_lt hfm measurable_const, ?_⟩
    rw [mean_eq hc hf (measurableSet_lt hfm measurable_const) a,
      integral_congr_ae (ae_of_all _ fun x => star_eq a x), ← balance_eq, ha, zero_div, zero_add]
  · rintro y ⟨s, hs, rfl⟩
    have hsm : MeasurableSet s := hs
    rw [mean_eq hc hf hsm a]
    have h1 := integral_mono (g_integrable (c := c) hf a)
      (weight_mul_integrable hc hsm (sub_integrable hf a)) (fun x => ge_g hc1 s a x)
    rw [← balance_eq, ha] at h1
    have h2 := div_nonneg h1 (W_pos (μ := μ) hc hsm).le
    linarith
  · refine ⟨{x | f x < a}, measurableSet_lt hfm measurable_const, ?_⟩
    rw [mean_eq hc hf (measurableSet_lt hfm measurable_const) a,
      integral_congr_ae (ae_of_all _ fun x => star_eq a x), ← balance_eq, ha, zero_div, zero_add]
  · rintro y ⟨s, hs, rfl⟩
    have hsm : MeasurableSet s := hs
    rw [mean_eq hc hf hsm a]
    have h1 := integral_mono (weight_mul_integrable hc hsm (sub_integrable hf a))
      (g_integrable (c := c) hf a) (fun x => le_g hc1 s a x)
    rw [← balance_eq, ha] at h1
    have h2 := div_nonpos_of_nonpos_of_nonneg h1 (W_pos (μ := μ) hc hsm).le
    linarith
