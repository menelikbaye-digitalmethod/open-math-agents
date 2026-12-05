import FormalConjectures.ErdosProblems.«114»

/-!
# The quadratic lemniscate
Bound the length of each inscribed polygon by the maximum modulus principle in
the complex parameter. The boundary parameters give rotated copies of the
lemniscate of $z^2-1$.
-/

open Set Metric Complex Polynomial MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

namespace Erdos114Two

private noncomputable abbrev J := Icc (-Real.pi) Real.pi
private noncomputable abbrev phase := circleMap 0 1

private def level (c : ℂ) : Set ℂ := {z | ‖z ^ 2 - c‖ = 1}
private noncomputable def length (c : ℂ) : ℝ≥0∞ := μH[1] (level c)

-- Variation bounds the image measure by reparametrizing the curve by its accumulated length.
private lemma image_le_variation {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) :
    μH[1] (f '' Icc a b) ≤ eVariationOn f (Icc a b) := by
  let S := Icc a b
  change μH[1] (f '' S) ≤ eVariationOn f S
  by_cases h : BoundedVariationOn f S
  · have hl := h.locallyBoundedVariationOn
    have ha : a ∈ S := ⟨le_rfl, hab⟩
    have hb : b ∈ S := ⟨hab, le_rfl⟩
    let A := variationOnFromTo f S a
    let g := naturalParameterization f S a
    have he : f '' S = g '' (A '' S) := by
      rw [image_image]
      exact image_congr fun x hx => (edist_eq_zero.mp
        (edist_naturalParameterization_eq_zero hl ha hx)).symm
    have hs : A '' S ⊆ Icc 0 (A b) := by
      have hm : MonotoneOn A S := variationOnFromTo.monotoneOn hl ha
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨variationOnFromTo.nonneg_of_le f S hx.1, hm hx hb hx.2⟩
    have hu : HasUnitSpeedOn g (A '' S) := has_unit_speed_naturalParameterization f hl ha
    have hg : LipschitzOnWith 1 g (A '' S) := by
      have H (x y : ℝ) (hx : x ∈ A '' S) (hy : y ∈ A '' S) (hxy : x ≤ y) :
          dist (g x) (g y) ≤ y - x := by
        have hed := eVariationOn.edist_le g (s := (A '' S) ∩ Icc x y)
          ⟨hx, le_rfl, hxy⟩ ⟨hy, hxy, le_rfl⟩
        rw [hasConstantSpeedOnWith_iff_ordered.mp hu hx hy hxy] at hed
        simp only [NNReal.coe_one, one_mul] at hed
        exact (edist_le_ofReal (sub_nonneg.mpr hxy)).mp hed
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro x hx y hy
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      rcases le_total x y with hxy | hyx
      · simpa [abs_of_nonpos (sub_nonpos.mpr hxy)] using H x y hx hy hxy
      · simpa [dist_comm (g y), abs_of_nonneg (sub_nonneg.mpr hyx)] using H y x hy hx hyx
    rw [he]
    have hμ : μH[1] (g '' (A '' S)) ≤ μH[1] (A '' S) := by
      simpa using hg.hausdorffMeasure_image_le (d := 1) zero_le_one
    refine hμ.trans ?_
    calc
      μH[1] (A '' S) ≤ μH[1] (Icc 0 (A b)) := measure_mono hs
      _ = eVariationOn f S := by
        have hA : A b = (eVariationOn f S).toReal := by
          change variationOnFromTo f S a b = _
          rw [variationOnFromTo.eq_of_le _ _ hab]
          simp [S]
        rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero, hA, ENNReal.ofReal_toReal h]
  · simp [BoundedVariationOn] at h
    simp [h]

private lemma measure_arc_add {S T : Set ℂ} (hT : IsCompact T) (h : (S ∩ T).Countable) :
    μH[1] S + μH[1] T = μH[1] (S ∪ T) := by
  have := Measure.nullSingletonClass_hausdorff ℂ zero_lt_one
  exact (measure_union₀ hT.isClosed.measurableSet.nullMeasurableSet (h.measure_zero _)).symm

-- A distance function onto the real line gives a lower bound by the chord of each subarc.
private lemma chord_le_image {f : ℝ → ℂ} {x y : ℝ} (hxy : x ≤ y)
    (hf : ContinuousOn f (Icc x y)) :
    edist (f y) (f x) ≤ μH[1] (f '' Icc x y) := by
  let d : ℂ → ℝ := fun z => dist z (f x)
  have hd : LipschitzWith 1 d := LipschitzWith.dist_left (f x)
  have h := intermediate_value_Icc hxy (hd.continuous.comp_continuousOn hf)
  have hs : Icc 0 (dist (f y) (f x)) ⊆ d '' (f '' Icc x y) := by
    rw [image_image]
    simpa [Function.comp_def, d] using h
  rw [edist_dist, ← sub_zero (dist (f y) (f x)), ← Real.volume_Icc, ← hausdorffMeasure_real]
  refine (measure_mono (μ := (μH[1] : Measure ℝ)) hs).trans ?_
  simpa only [ENNReal.coe_one, ENNReal.rpow_one, one_mul] using
    hd.hausdorffMeasure_image_le (d := 1) zero_le_one (f '' Icc x y)

-- An arc that is injective except at one image point has variation at most its measure.
private lemma variation_le_image {f : ℝ → ℂ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (he : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f x = f y → x = y ∨ f x = f b) :
    eVariationOn f (Icc a b) ≤ μH[1] (f '' Icc a b) := by
  unfold eVariationOn
  refine iSup_le fun ⟨n, u, hm, hu⟩ => ?_
  have hsub (i j : ℕ) : Icc (u i) (u j) ⊆ Icc a b := Icc_subset_Icc (hu i).1 (hu j).2
  have H (n : ℕ) :
      ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ≤
        μH[1] (f '' Icc (u 0) (u n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn := hm (Nat.le_succ n)
      have h₀ := hm (Nat.zero_le n)
      let S := f '' Icc (u 0) (u n)
      let T := f '' Icc (u n) (u (n + 1))
      have ht := isCompact_Icc.image_of_continuousOn (hf.mono (hsub n (n + 1)))
      have hd : (S ∩ T).Countable := by
        refine (show ({f (u n), f b} : Set ℂ).Countable by simp).mono ?_
        rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
        rcases he x (hsub _ _ hx) y (hsub _ _ hy) hyx.symm with rfl | heq
        · have : x = u n := le_antisymm hx.2 hy.1
          simp [this]
        · simp [heq]
      rw [Finset.sum_range_succ, ← Icc_union_Icc_eq_Icc h₀ hn, image_union, ← measure_arc_add ht hd]
      exact add_le_add ih (chord_le_image hn (hf.mono (hsub _ _)))
  exact (H n).trans (measure_mono (image_mono (hsub _ _)))

private lemma phase_cases {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) (h : phase x = phase y) :
    x = y ∨ x = Real.pi ∨ y = Real.pi := by
  by_cases h₁ : x = Real.pi
  · exact Or.inr (Or.inl h₁)
  by_cases h₂ : y = Real.pi
  · exact Or.inr (Or.inr h₂)
  exact Or.inl (injOn_circleMap_of_abs_sub_le' one_ne_zero
    (show Real.pi - -Real.pi ≤ 2 * Real.pi by linarith)
    ⟨hx.1, lt_of_le_of_ne hx.2 h₁⟩ ⟨hy.1, lt_of_le_of_ne hy.2 h₂⟩ h)

private lemma phase_norm (t : ℝ) : ‖phase t‖ = 1 := by simp [phase]

private lemma phase_arg {w : ℂ} (hw : ‖w‖ = 1) : phase w.arg = w := by
  simpa [phase, circleMap_zero, hw] using norm_mul_exp_arg_mul_I w

-- Squaring identifies the two arcs, with overlap only at endpoints or the origin.
private lemma length_eq_variation {f : ℝ → ℂ} {c : ℂ} (hf : ContinuousOn f J)
    (hs : ∀ t ∈ J, f t ^ 2 = c + phase t) : length c = 2 * eVariationOn f J := by
  let S := f '' J
  let T := (fun z : ℂ => -z) '' S
  have hlevel : level c = S ∪ T := by
    ext z
    constructor
    · intro hz
      let w := z ^ 2 - c
      have hw : ‖w‖ = 1 := hz
      have ht : w.arg ∈ J := ⟨(neg_pi_lt_arg w).le, arg_le_pi w⟩
      have hsq : z ^ 2 = f w.arg ^ 2 := by rw [hs _ ht, phase_arg hw]; simp [w]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact Or.inl ⟨_, ht, h.symm⟩
      · exact Or.inr ⟨_, ⟨_, ht, rfl⟩, h.symm⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
      · simp [level, hs _ ht]
      · simp [level, hs _ ht]
  have hcases (x y : ℝ) (hx : x ∈ J) (hy : y ∈ J) (h : f x ^ 2 = f y ^ 2) :=
    phase_cases hx hy (add_left_cancel (by simpa only [hs _ hx, hs _ hy] using h))
  have H : μH[1] S = eVariationOn f J := by
    apply le_antisymm (image_le_variation (by linarith [Real.pi_pos]))
    apply variation_le_image hf
    intro x hx y hy h
    rcases hcases x y hx hy (congrArg (· ^ 2) h) with hxy | rfl | rfl
    · exact Or.inl hxy
    · exact Or.inr rfl
    · exact Or.inr h
  have hd : (S ∩ T).Countable := by
    refine (show ({0, f Real.pi, -f Real.pi} : Set ℂ).Countable by simp).mono ?_
    rintro _ ⟨⟨x, hx, rfl⟩, ⟨_, ⟨y, hy, rfl⟩, h⟩⟩
    have hsq : f x ^ 2 = f y ^ 2 := by rw [← h, neg_sq]
    rcases hcases x y hx hy hsq with rfl | rfl | rfl
    · have : f x = 0 := by linear_combination -h / 2
      simp [this]
    · simp
    · simp [← h]
  have ht : IsCompact T := (isCompact_Icc.image_of_continuousOn hf).image continuous_neg
  have hn : μH[1] T = μH[1] S :=
    (Isometry.of_dist_eq fun x y : ℂ => dist_neg_neg x y).hausdorffMeasure_image (.inl zero_le_one) S
  rw [length, hlevel, ← measure_arc_add ht hd, hn, H, two_mul]

private lemma phase_half_sq (t : ℝ) : phase (t / 2) ^ 2 = phase t := by
  rw [circleMap_zero_pow]
  norm_num
  congr 1
  ring

private lemma phase_mul_neg (t : ℝ) : phase t * phase (-t) = 1 := by
  rw [circleMap_zero_mul]
  simp [circleMap]

private lemma phase_cont : Continuous phase := continuous_circleMap 0 1

private lemma length_norm (z : ℂ) : length z = length (‖z‖ : ℂ) := by
  let q : Circle := ⟨phase (z.arg / 2), mem_sphere_zero_iff_norm.mpr (phase_norm _)⟩
  have hq : (q : ℂ) ^ 2 * (‖z‖ : ℂ) = z := by
    change phase (z.arg / 2) ^ 2 * (‖z‖ : ℂ) = z
    rw [phase_half_sq, mul_comm]
    simp [phase, circleMap_zero]
  let e : ℂ ≃ᵢ ℂ := (rotation q).toIsometryEquiv
  have he : ∀ w, e w = (q : ℂ) * w := rotation_apply q
  have hS : level (‖z‖ : ℂ) = e ⁻¹' level z := by
    ext w
    change (‖w ^ 2 - (‖z‖ : ℂ)‖ = 1) ↔ ‖(e w) ^ 2 - z‖ = 1
    have hev : (e w) ^ 2 - z = (q : ℂ) ^ 2 * (w ^ 2 - (‖z‖ : ℂ)) := by
      rw [he, mul_pow, mul_sub, hq]
    rw [hev, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
  rw [length, length, hS, e.hausdorffMeasure_preimage]

private lemma length_quadratic (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 2) :
    Erdos114.lemniscateLength p = length ((p.coeff 1 / 2) ^ 2 - p.coeff 0) := by
  have h := hp.as_sum
  rw [hd] at h
  have h₀ : p = X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
    conv_lhs => rw [h]
    simp [Finset.sum_range_succ]
    ring
  let e : ℂ ≃ᵢ ℂ := IsometryEquiv.addRight (p.coeff 1 / 2)
  have he (z : ℂ) : p.eval z = (e z) ^ 2 - ((p.coeff 1 / 2) ^ 2 - p.coeff 0) := by
    change p.eval z = (z + p.coeff 1 / 2) ^ 2 - _
    conv_lhs => rw [h₀]
    simp
    ring
  have hS : Erdos114.lemniscate p = e ⁻¹' level ((p.coeff 1 / 2) ^ 2 - p.coeff 0) := by
    ext z
    simp [Erdos114.lemniscate, level, he]
  rw [Erdos114.lemniscateLength, hS, IsometryEquiv.hausdorffMeasure_preimage, length]

private abbrev disk := ball (0 : ℂ) 1

-- Rotate each chord by a constant so that the polygon length is the norm of a holomorphic sum.
private lemma variation_max {F : ℂ → ℝ → ℂ} {a : ℂ} {M : ℝ≥0∞} (ha : ‖a‖ ≤ 1)
    (hF : ∀ t, DiffContOnCl ℂ (fun z => F z t) disk)
    (hb : ∀ z, ‖z‖ = 1 → eVariationOn (F z) J ≤ M) :
    eVariationOn (F a) J ≤ M := by
  by_cases hM : M = ∞
  · simp [hM]
  unfold eVariationOn
  refine iSup_le fun ⟨n, u, hm, hu⟩ => ?_
  let D (z : ℂ) (i : ℕ) := F z (u (i + 1)) - F z (u i)
  let w (i : ℕ) := conj (D a i) / (‖D a i‖ : ℂ)
  let G (z : ℂ) := ∑ i ∈ Finset.range n, w i * D z i
  have hnorm (i : ℕ) : ‖w i‖ ≤ 1 := by
    simpa [w, norm_div] using div_self_le_one (‖D a i‖)
  have hw (i : ℕ) : w i * D a i = (‖D a i‖ : ℂ) := by
    by_cases h : D a i = 0
    · simp [w, h]
    dsimp only [w]
    rw [div_mul_eq_mul_div, mul_comm (conj _), mul_conj']
    field_simp [(ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))]
  have hG : DiffContOnCl ℂ G disk := by
    have hd (i : ℕ) : DiffContOnCl ℂ (fun z => w i * D z i) disk :=
      (hF (u (i + 1))).sub (hF (u i)) |>.const_smul (w i)
    exact ⟨DifferentiableOn.fun_sum (fun i _ => (hd i).differentiableOn),
      continuousOn_finsetSum _ (fun i _ => (hd i).continuousOn)⟩
  have hsum (z : ℂ) :
      (∑ i ∈ Finset.range n, edist (F z (u (i + 1))) (F z (u i))) =
        ENNReal.ofReal (∑ i ∈ Finset.range n, ‖D z i‖) := by
    simp_rw [edist_dist, dist_eq_norm]
    exact (ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg (D z i)).symm
  have hGa : ‖G a‖ = ∑ i ∈ Finset.range n, ‖D a i‖ := by
    simp only [G, hw, ← ofReal_sum, norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hmax : ‖G a‖ ≤ M.toReal := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball (x := (0 : ℂ)) (r := 1)) hG
    · intro z hz
      have hz' : ‖z‖ = 1 := by simpa [disk, frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] using hz
      have hle := (eVariationOn.sum_le (f := F z) (n := n) hm hu).trans (hb z hz')
      rw [hsum, ENNReal.ofReal_le_iff_le_toReal hM] at hle
      calc
        ‖G z‖ ≤ ∑ i ∈ Finset.range n, ‖w i * D z i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range n, ‖D z i‖ := Finset.sum_le_sum fun i _ => by
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hnorm i)
        _ ≤ M.toReal := hle
    · change a ∈ closure (ball (0 : ℂ) 1)
      rw [closure_ball _ one_ne_zero]
      exact mem_closedBall_zero_iff.mpr ha
  rw [hsum, ← hGa, ENNReal.ofReal_le_iff_le_toReal hM]
  exact hmax

private lemma length_le_of_family {F : ℂ → ℝ → ℂ} {a c : ℂ} (ha : ‖a‖ ≤ 1)
    (hF : ∀ t, DiffContOnCl ℂ (fun z => F z t) disk)
    (hc : length c = 2 * eVariationOn (F a) J)
    (hb : ∀ z, ‖z‖ = 1 → length 1 = 2 * eVariationOn (F z) J) :
    length c ≤ length 1 := by
  have h := variation_max ha hF (M := length 1 / 2) fun z hz => by
    rw [hb z hz, mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by simp)]
  calc
    length c = 2 * eVariationOn (F a) J := hc
    _ ≤ 2 * (length 1 / 2) := mul_le_mul_of_nonneg_left h zero_le_two
    _ = length 1 := ENNReal.mul_div_cancel (by norm_num) (by simp)

private lemma root_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by simp [Complex.sqrt]

private lemma root_add_ne (z : ℂ) : Complex.sqrt z + 1 ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  rw [add_re, one_re, zero_re, Complex.sqrt, cpow_inv_two_re] at hh
  linarith [Real.sqrt_nonneg ((‖z‖ + z.re) / 2)]

private lemma re_base (a : ℂ) (t : ℝ) : 1 - ‖a‖ ≤ (1 + a * phase t).re := by
  have h := Complex.abs_re_le_norm (a * phase t)
  rw [norm_mul, phase_norm, mul_one, abs_le] at h
  simpa [sub_eq_add_neg, add_re, one_re] using add_le_add_left h.1 (1 : ℝ)

private noncomputable def root (a : ℂ) (t : ℝ) := Complex.sqrt (1 + a * phase t)

private lemma root_cont {a : ℂ} (ha : ‖a‖ ≤ 1) : Continuous (root a) := by
  have h : Continuous (fun t => 1 + a * phase t) :=
    continuous_const.add (continuous_const.mul phase_cont)
  exact continuous_iff_continuousAt.mpr fun t =>
    (Complex.continuousAt_sqrt (.inl (by linarith [re_base a t]))).comp h.continuousAt

private lemma root_disk (t : ℝ) : DiffContOnCl ℂ (fun a => root a t) disk := by
  have h : Differentiable ℂ (fun a => 1 + a * phase t) := by fun_prop
  apply DiffContOnCl.mk_ball
  · intro a ha
    have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    exact ((Complex.differentiableAt_sqrt (.inl (by linarith [re_base a t]))).comp a
      (h a)).differentiableWithinAt
  · intro a ha
    have ha' : ‖a‖ ≤ 1 := mem_closedBall_zero_iff.mp ha
    exact ((Complex.continuousAt_sqrt (.inl (by linarith [re_base a t]))).comp
      h.continuous.continuousAt).continuousWithinAt

-- Inside the parameter disk, factor out the unit exponential before taking the square root.
private noncomputable def inner (a : ℂ) (t : ℝ) := phase (t / 2) * root a (-t)

private lemma inner_length {a : ℂ} (ha : ‖a‖ ≤ 1) :
    length a = 2 * eVariationOn (inner a) J := by
  apply length_eq_variation
  · exact ((phase_cont.comp (by fun_prop)).mul ((root_cont ha).comp continuous_neg)).continuousOn
  · intro t _
    rw [inner, mul_pow, phase_half_sq, root, root_sq]
    calc
      phase t * (1 + a * phase (-t)) = a * (phase t * phase (-t)) + phase t := by ring
      _ = a + phase t := by rw [phase_mul_neg, mul_one]

private lemma inner_bound {a : ℂ} (ha : ‖a‖ ≤ 1) : length a ≤ length 1 := by
  refine length_le_of_family (F := inner) ha (fun t => (root_disk (-t)).const_smul (phase (t / 2)))
    (inner_length ha) fun z hz => ?_
  simpa [length_norm z, hz] using inner_length hz.le

-- For large centers, subtract the constant part of the root and rationalize.
-- The resulting family stays holomorphic when the reciprocal parameter is zero.
private noncomputable def outer (a : ℂ) (t : ℝ) := a * phase t / (root (a ^ 2) t + 1)

private lemma outer_sq {a : ℂ} (ha : a ≠ 0) (t : ℝ) :
    (outer a t + a⁻¹) ^ 2 = a⁻¹ ^ 2 + phase t := by
  have h := root_sq (1 + a ^ 2 * phase t)
  change root (a ^ 2) t ^ 2 = _ at h
  have he : outer a t + a⁻¹ = root (a ^ 2) t / a := by
    have hden : root (a ^ 2) t + 1 ≠ 0 := root_add_ne _
    have hmul : a * outer a t = root (a ^ 2) t - 1 := by
      rw [outer, ← mul_div_assoc]
      apply (div_eq_iff hden).mpr
      linear_combination -h
    apply (eq_div_iff ha).mpr
    rw [mul_comm _ a, mul_add, hmul, mul_inv_cancel₀ ha, sub_add_cancel]
  rw [he, div_pow, h]
  field_simp [ha]

private lemma norm_sq_le {a : ℂ} (ha : ‖a‖ ≤ 1) : ‖a ^ 2‖ ≤ 1 := by
  simpa [norm_pow] using pow_le_one₀ (norm_nonneg a) ha (n := 2)

private lemma outer_length {a : ℂ} (ha₀ : a ≠ 0) (ha : ‖a‖ ≤ 1) :
    length (a⁻¹ ^ 2) = 2 * eVariationOn (outer a) J := by
  have h : Continuous (outer a) :=
    (continuous_const.mul phase_cont).div ((root_cont (norm_sq_le ha)).add continuous_const)
      fun t => root_add_ne (1 + a ^ 2 * phase t)
  rw [length_eq_variation (f := fun t => outer a t + a⁻¹)
    (h.add continuous_const).continuousOn (fun t _ => outer_sq ha₀ t)]
  simp [eVariationOn, edist_dist, dist_add_right]

private lemma outer_disk (t : ℝ) : DiffContOnCl ℂ (fun a => outer a t) disk := by
  have hp : Differentiable ℂ (fun a : ℂ => a ^ 2) := by fun_prop
  have hm : MapsTo (fun a : ℂ => a ^ 2) disk disk := by
    intro a ha
    have : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    apply mem_ball_zero_iff.mpr
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg a) this (by decide)
  have hd := ((root_disk t).comp hp.diffContOnCl hm).add_const 1
  have hN : Differentiable ℂ (fun a : ℂ => a * phase t) := by fun_prop
  have h₀ (a : ℂ) : root (a ^ 2) t + 1 ≠ 0 := root_add_ne _
  exact ⟨hN.differentiableOn.div hd.differentiableOn (fun a _ => h₀ a),
    hN.continuous.continuousOn.div hd.continuousOn (fun a _ => h₀ a)⟩

private lemma outer_bound {a : ℂ} (ha₀ : a ≠ 0) (ha : ‖a‖ ≤ 1) :
    length (a⁻¹ ^ 2) ≤ length 1 := by
  refine length_le_of_family ha outer_disk (outer_length ha₀ ha) fun z hz => ?_
  have hz₀ : z ≠ 0 := by
    intro h
    simp [h] at hz
  have h := outer_length hz₀ hz.le
  rwa [length_norm (z⁻¹ ^ 2), norm_pow, norm_inv, hz, inv_one, one_pow, ofReal_one] at h

private lemma length_bound (z : ℂ) : length z ≤ length 1 := by
  rw [length_norm z]
  by_cases h : ‖z‖ ≤ 1
  · exact inner_bound (by simpa using h)
  · let a : ℂ := ((Real.sqrt ‖z‖ : ℝ) : ℂ)⁻¹
    have hs : 1 ≤ Real.sqrt ‖z‖ := Real.one_le_sqrt.mpr (le_of_lt (lt_of_not_ge h))
    have ha₀ : a ≠ 0 := by
      exact inv_ne_zero (ofReal_ne_zero.mpr (by linarith))
    have ha : ‖a‖ ≤ 1 := by
      simpa [a, norm_inv, norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]
        using inv_le_one_of_one_le₀ hs
    simpa [a, ← ofReal_pow, Real.sq_sqrt (norm_nonneg z)] using outer_bound ha₀ ha

end Erdos114Two

theorem OMA.solution : type_of% @Erdos114.erdos_114.variants.two := by
  intro p hp hd
  have h : Erdos114.lemniscate (X ^ 2 - 1) = Erdos114Two.level 1 := by
    ext z
    simp [Erdos114.lemniscate, Erdos114Two.level]
  rw [Erdos114Two.length_quadratic p hp hd, Erdos114.lemniscateLength, h]
  exact Erdos114Two.length_bound _
