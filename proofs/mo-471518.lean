import OMAStatements.S_mo_471518

open MeasureTheory Set Filter Complex
open scoped Real FourierTransform Convolution Topology

open OMA.S_mo_471518

private noncomputable def l1 (f : ℝ → ℂ) : ℝ := ∫ t : ℝ, ‖f t‖

private noncomputable def conv (f g : ℝ → ℂ) : ℝ → ℂ :=
  f ⋆[ContinuousLinearMap.mul ℂ ℂ] g

private noncomputable def causal (c : ℝ) (r b : ℂ) (t : ℝ) : ℂ :=
  (Ioi (0 : ℝ)).indicator (fun u : ℝ => b * Complex.exp ((r - c) * u)) t

private theorem causal_integrable {c : ℝ} {r b : ℂ} (h : r.re < c) :
    Integrable (causal c r b) := by
  have hre : (r - (c : ℂ)).re < 0 := by simpa [sub_re] using sub_neg.mpr h
  exact (integrable_indicator_iff measurableSet_Ioi).2
    ((integrableOn_exp_mul_complex_Ioi hre 0).const_mul b)

private theorem causal_l1 {c : ℝ} {r b : ℂ} (h : r.re < c) :
    l1 (causal c r b) = ‖b‖ / (c - r.re) := by
  have hneg : r.re - c < 0 := sub_neg.mpr h
  unfold l1 causal
  simp_rw [norm_indicator_eq_indicator_norm, norm_mul, norm_exp, mul_re, sub_re, ofReal_re,
    ofReal_im, mul_zero, sub_zero]
  rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_exp_mul_Ioi hneg]
  simp only [mul_zero, Real.exp_zero, neg_div, ← div_neg, neg_sub, mul_one_div]

private theorem causal_fourier {c : ℝ} {r b : ℂ} (h : r.re < c) (y : ℝ) :
    𝓕 (causal c r b) (y / (2 * Real.pi)) = b / ((c : ℂ) + y * I - r) := by
  have hneg : (r - (c : ℂ) - y * I).re < 0 := by
    simpa [sub_re, mul_re, I_re, I_im] using sub_neg.mpr h
  have hp : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  rw [Real.fourier_real_eq_integral_exp_smul]
  calc
    _ = ∫ t : ℝ, (Ioi (0 : ℝ)).indicator
          (fun u : ℝ => b * Complex.exp ((r - (c : ℂ) - y * I) * u)) t := by
      apply integral_congr_ae
      filter_upwards with t
      by_cases ht : 0 < t
      · have ht' : t ∈ Ioi (0 : ℝ) := ht
        simp only [causal, indicator_of_mem ht', smul_eq_mul]
        calc
          _ = b * (Complex.exp (↑(-2 * π * t * (y / (2 * π))) * I) *
              Complex.exp ((r - (c : ℂ)) * t)) := by ring
          _ = _ := by
            rw [← Complex.exp_add]
            congr 2
            have heq : -2 * π * t * (y / (2 * π)) = -(t * y) := by
              field_simp [hp]
            rw [heq, ofReal_neg, ofReal_mul]
            ring
      · have ht' : t ∉ Ioi (0 : ℝ) := ht
        simp [causal, indicator_of_notMem ht']
    _ = b / ((c : ℂ) + y * I - r) := by
      rw [integral_indicator measurableSet_Ioi, integral_const_mul,
        integral_exp_mul_complex_Ioi hneg]
      simp only [ofReal_zero, mul_zero, Complex.exp_zero, neg_div, ← div_neg, mul_one_div]
      congr 1
      ring

private theorem fourier_add_apply {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (w : ℝ) :
    𝓕 (f + g) w = 𝓕 f w + 𝓕 g w := by
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_add
    ((Real.fourierIntegral_convergent_iff w).2 hf) ((Real.fourierIntegral_convergent_iff w).2 hg)]
  simp_rw [Pi.add_apply, smul_add]

private theorem conv_integrable {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (conv f g) := hf.integrable_convolution _ hg

private theorem conv_l1_le {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    l1 (conv f g) ≤ l1 f * l1 g := by
  let right := (fun t : ℝ => ‖f t‖) ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun t : ℝ => ‖g t‖)
  have hi : Integrable right := hf.norm.integrable_convolution _ hg.norm
  calc
    l1 (conv f g) ≤ ∫ t, right t := by
      apply integral_mono (conv_integrable hf hg).norm hi
      intro t
      simpa only [conv, right, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply',
        norm_mul] using
        (norm_integral_le_integral_norm (fun u : ℝ => f u * g (t - u)))
    _ = l1 f * l1 g := by
      exact integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf.norm hg.norm

private theorem conv_causal {f g : ℝ → ℂ} (hf : ∀ t ≤ 0, f t = 0)
    (hg : ∀ t ≤ 0, g t = 0) {t : ℝ} (ht : t ≤ 0) : conv f g t = 0 := by
  unfold conv
  rw [MeasureTheory.convolution_def]
  apply integral_eq_zero_of_ae
  filter_upwards with u
  simp only [ContinuousLinearMap.mul_apply']
  by_cases hu : u ≤ 0
  · simp [hf u hu]
  · simp [hg (t - u) (by linarith)]

private noncomputable def density (c : ℝ) : List (ℂ × ℂ) → ℝ → ℂ
  | [] => 0
  | (r, b) :: xs => causal c r b + density c xs + conv (causal c r b) (density c xs)

private theorem l1_nonneg (f : ℝ → ℂ) : 0 ≤ l1 f := integral_nonneg fun _ => norm_nonneg _

private theorem l1_add_le {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    l1 (f + g) ≤ l1 f + l1 g := by
  rw [l1, l1, l1, ← integral_add hf.norm hg.norm]
  exact integral_mono (hf.add hg).norm (hf.norm.add hg.norm) fun t => norm_add_le _ _

private theorem density_spec (c δ B : ℝ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (xs : List (ℂ × ℂ))
    (hxs : ∀ p ∈ xs, p.1.re ≤ c - δ ∧ ‖p.2‖ ≤ B) :
    Integrable (density c xs) ∧ (∀ t ≤ 0, density c xs t = 0) ∧
    l1 (density c xs) ≤ (1 + B / δ) ^ xs.length - 1 ∧
    ∀ y : ℝ, 1 + 𝓕 (density c xs) (y / (2 * Real.pi)) =
      (xs.map fun p => 1 + p.2 / ((c : ℂ) + y * I - p.1)).prod := by
  induction xs with
  | nil =>
    refine ⟨integrable_zero _ _ _, fun t _ => rfl, ?_, ?_⟩
    · simp [density, l1]
    · intro y
      simp [density, Real.fourier_real_eq_integral_exp_smul]
  | cons p xs ih =>
    obtain ⟨hp, hb⟩ := hxs p (by simp)
    have hp' : p.1.re < c := by linarith
    obtain ⟨hi, hz, hb', hF⟩ := ih (fun q hq => hxs q (List.mem_cons_of_mem _ hq))
    have hc := causal_integrable (b := p.2) hp'
    have hv := conv_integrable hc hi
    have hcb : l1 (causal c p.1 p.2) ≤ B / δ := by
      rw [causal_l1 hp']
      exact div_le_div_of_nonneg_right hb (by linarith) |>.trans
        (div_le_div_of_nonneg_left hB hδ (by linarith))
    have hcz : ∀ t ≤ 0, causal c p.1 p.2 t = 0 := by
      intro t ht
      exact indicator_of_notMem (not_lt.mpr ht) _
    refine ⟨(hc.add hi).add hv, ?_, ?_, ?_⟩
    · intro t ht
      simp [density, hcz t ht, hz t ht, conv_causal hcz hz ht]
    · rw [density, List.length_cons, pow_succ]
      calc
        l1 (causal c p.1 p.2 + density c xs + conv (causal c p.1 p.2) (density c xs)) ≤
            (l1 (causal c p.1 p.2) + l1 (density c xs)) +
              l1 (causal c p.1 p.2) * l1 (density c xs) := by
          linarith [l1_add_le (hc.add hi) hv, l1_add_le hc hi, conv_l1_le hc hi]
        _ = (1 + l1 (causal c p.1 p.2)) * (1 + l1 (density c xs)) - 1 := by ring
        _ ≤ _ := by
          apply sub_le_sub_right
          rw [mul_comm ((1 + B / δ) ^ xs.length)]
          exact mul_le_mul (by linarith) (by linarith)
            (by linarith [l1_nonneg (density c xs)]) (by positivity)
    · intro y
      rw [density, fourier_add_apply (hc.add hi) hv, fourier_add_apply hc hi, conv,
        Real.fourier_mul_convolution_eq hc hi, List.map_cons, List.prod_cons, ← hF y,
        ← causal_fourier hp' (b := p.2) y]
      ring

private theorem div_prod {α : Type*} (xs : List α) (f g : α → ℂ) :
    (xs.map fun x => f x / g x).prod = (xs.map f).prod / (xs.map g).prod :=
  xs.prod_hom₂ (· / ·) (by intro a b c d; simp only [div_eq_mul_inv, mul_inv]; ring)
    (div_one 1) f g

private theorem root_prod_ne_zero (xs : List ℂ) (s : ℂ) (h : ∀ r ∈ xs, s ≠ r) :
    (xs.map fun r => s - r).prod ≠ 0 := by
  apply List.prod_ne_zero
  intro hz
  obtain ⟨r, hr, h0⟩ := List.mem_map.mp hz
  exact sub_ne_zero.mpr (h r hr) h0

private theorem ratio_eq (k s : ℂ) (hk : k ≠ 0) (zeros poles : List ℂ) (a : ℝ)
    (hz : ∀ r ∈ zeros, s ≠ r) (hp : ∀ r ∈ poles, s ≠ r)
    (hpa : ∀ r ∈ poles, s - (a : ℂ) ≠ r) :
    rational k zeros poles (s - a) / rational k zeros poles s =
      ((zeros.map fun r => 1 + (-(a : ℂ)) / (s - r)).prod) *
      ((poles.map fun r => 1 + (a : ℂ) / (s - ((a : ℂ) + r))).prod) := by
  have hzeros : (zeros.map fun r => 1 + (-(a : ℂ)) / (s - r)).prod =
      (zeros.map fun r => s - (a : ℂ) - r).prod / (zeros.map fun r => s - r).prod := by
    rw [← div_prod]
    apply congrArg List.prod
    apply List.map_congr_left
    intro r hr
    field_simp [sub_ne_zero.mpr (hz r hr)]
    ring
  have hpoles : (poles.map fun r => 1 + (a : ℂ) / (s - ((a : ℂ) + r))).prod =
      (poles.map fun r => s - r).prod / (poles.map fun r => s - (a : ℂ) - r).prod := by
    rw [← div_prod]
    apply congrArg List.prod
    apply List.map_congr_left
    intro r hr
    have he : s - ((a : ℂ) + r) = s - (a : ℂ) - r := by ring
    rw [he]
    field_simp [sub_ne_zero.mpr (hpa r hr)]
    ring
  rw [hzeros, hpoles]
  unfold rational
  have hz0 := root_prod_ne_zero zeros s hz
  have hp0 := root_prod_ne_zero poles s hp
  have hpa0 := root_prod_ne_zero poles (s - (a : ℂ)) hpa
  field_simp [hk, hz0, hp0, hpa0]

private noncomputable def terms (zeros poles : List ℂ) (a : ℝ) : List (ℂ × ℂ) :=
  (zeros.map fun r => (r, -(a : ℂ))) ++ (poles.map fun r => ((a : ℂ) + r, (a : ℂ)))

private theorem density_nil_amplitude (c : ℝ) (xs : List ℂ) :
    density c (xs.map fun r => (r, (0 : ℂ))) = 0 := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    have hz : causal c r 0 = 0 := by
      ext t
      by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [causal, ht]
    have hc : conv (0 : ℝ → ℂ) 0 = 0 := by
      ext t
      simp [conv, MeasureTheory.convolution_def]
    simpa [density, hz, ih] using hc

private theorem force_atom (g f : ℝ → ℂ) (b : ℂ)
    (h : ∀ y : ℝ, b + 𝓕 f (y / (2 * π)) = 1 + 𝓕 g (y / (2 * π))) : b = 1 := by
  have hp : (2 * π : ℝ) ≠ 0 := by positivity
  have heq : (fun w : ℝ => b + 𝓕 f w) = fun w : ℝ => 1 + 𝓕 g w := by
    funext w
    convert h (w * (2 * π)) using 2 <;> field_simp [hp]
  have hf : Tendsto (fun w => b + 𝓕 f w) (cocompact ℝ) (𝓝 b) := by
    simpa only [add_zero] using (Real.zero_at_infty_fourier f).const_add b
  have hg : Tendsto (fun w => 1 + 𝓕 g w) (cocompact ℝ) (𝓝 (1 : ℂ)) := by
    simpa only [add_zero] using (Real.zero_at_infty_fourier g).const_add (1 : ℂ)
  exact tendsto_nhds_unique (heq ▸ hf) hg

theorem OMA.solution : type_of% @OMA.S_mo_471518.main := by
  constructor
  · intro k hk zeros poles c δ hδ hzeros hpoles
    let g (a : ℝ) := density c (terms zeros poles a)
    have bound (a : ℝ) (ha : |a| ≤ 1) :
        ∀ p ∈ terms zeros poles a, p.1.re ≤ c - δ ∧ ‖p.2‖ ≤ |a| := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
        exact ⟨hzeros r hr, by simp⟩
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
        refine ⟨?_, by simp⟩
        simp only [add_re, ofReal_re]
        linarith [hpoles r hr, le_abs_self a]
    have hlen (a : ℝ) : (terms zeros poles a).length = zeros.length + poles.length := by
      simp [terms]
    refine ⟨g, ?_, ?_, ?_⟩
    · have he : terms zeros poles 0 = ((zeros ++ poles).map fun r => (r, (0 : ℂ))) := by
        simp [terms]
      simpa only [g, he] using density_nil_amplitude c (zeros ++ poles)
    · have hcont : Continuous fun a : ℝ => (1 + |a| / δ) ^ (zeros.length + poles.length) - 1 := by
        fun_prop
      have ht : Tendsto (fun a : ℝ => (1 + |a| / δ) ^ (zeros.length + poles.length) - 1)
          (𝓝 0) (𝓝 0) := by simpa [ContinuousAt] using hcont.continuousAt (x := 0)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      · exact Eventually.of_forall fun a => l1_nonneg (g a)
      · filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)] with a ha
        have ha' : |a| ≤ 1 := abs_le.mpr ⟨ha.1.le, ha.2.le⟩
        simpa only [hlen a, g, l1] using (density_spec c δ |a| hδ (abs_nonneg a) _ (bound a ha')).2.2.1
    · intro a ha
      obtain ⟨hi, hz, hb, hF⟩ := density_spec c δ |a| hδ (abs_nonneg a) _ (bound a ha)
      have hformula (y : ℝ) :
          1 + 𝓕 (g a) (y / (2 * π)) =
            rational k zeros poles ((c : ℂ) + y * I - a) /
              rational k zeros poles ((c : ℂ) + y * I) := by
        let s : ℂ := (c : ℂ) + y * I
        have hs : s.re = c := by simp [s, add_re, mul_re, I_re, I_im]
        have hz' : ∀ r ∈ zeros, s ≠ r := by
          intro r hr he
          have hre := congrArg Complex.re he
          rw [hs] at hre
          linarith [hzeros r hr]
        have hp' : ∀ r ∈ poles, s ≠ r := by
          intro r hr he
          have hre := congrArg Complex.re he
          rw [hs] at hre
          linarith [hpoles r hr]
        have hpa : ∀ r ∈ poles, s - (a : ℂ) ≠ r := by
          intro r hr he
          have hre := congrArg Complex.re he
          rw [sub_re, hs, ofReal_re] at hre
          linarith [hpoles r hr, le_abs_self a]
        rw [ratio_eq k s hk zeros poles a hz' hp' hpa]
        simpa [g, terms, List.map_map, Function.comp_def, s] using hF y
      refine ⟨hi, hz, by simpa only [hlen a, g, l1] using hb, hformula, ?_⟩
      intro b f _ hf
      exact force_atom (g a) f b fun y => (hf y).trans (hformula y).symm
  · intro κ a s
    rw [← Complex.exp_sub]
    congr 1
    ring
