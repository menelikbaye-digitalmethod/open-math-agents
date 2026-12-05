import OMAStatements.S_mo_443116

open MeasureTheory
open scoped Topology

namespace EmbeddedBoundState

private noncomputable def h (δ x : ℝ) : ℝ := δ * (x - Real.sin x * Real.cos x)

private noncomputable def denom (δ x : ℝ) : ℝ := 1 + h δ x ^ 2

private noncomputable def wave (δ x : ℝ) : ℝ := Real.sin x / denom δ x

private noncomputable def pot (δ x : ℝ) : ℝ :=
  -16 * δ * Real.sin x * Real.cos x * (h δ x / denom δ x) +
    8 * δ ^ 2 * Real.sin x ^ 4 * (4 * (h δ x / denom δ x) ^ 2 - 1 / denom δ x)

private lemma denom_pos (δ x : ℝ) : 0 < denom δ x := by
  unfold denom
  positivity

private lemma hprime (δ x : ℝ) :
    HasDerivAt (h δ) (2 * δ * Real.sin x ^ 2) x := by
  have hf := ((hasDerivAt_id x).sub
    ((Real.hasDerivAt_sin x).fun_mul (Real.hasDerivAt_cos x))).const_mul δ
  have he : δ * (1 - (Real.cos x * Real.cos x + Real.sin x * -Real.sin x)) =
      2 * δ * Real.sin x ^ 2 := by
    linear_combination -δ * Real.sin_sq_add_cos_sq x
  rw [← he]
  exact hf

private lemma denom_prime (δ x : ℝ) :
    HasDerivAt (denom δ) (4 * δ * h δ x * Real.sin x ^ 2) x := by
  have hf := ((hprime δ x).pow 2).const_add 1
  convert hf using 1 <;> try rfl
  norm_num
  ring

private noncomputable def dPrime (δ x : ℝ) : ℝ := 4 * δ * h δ x * Real.sin x ^ 2

private lemma dPrime_deriv (δ x : ℝ) :
    HasDerivAt (dPrime δ) (8 * δ ^ 2 * Real.sin x ^ 4 +
      8 * δ * h δ x * Real.sin x * Real.cos x) x := by
  convert ((hprime δ x).fun_mul ((Real.hasDerivAt_sin x).pow 2)).const_mul (4 * δ)
    using 1 <;> try rfl
  · funext y
    change 4 * δ * h δ y * Real.sin y ^ 2 = 4 * δ * (h δ y * Real.sin y ^ 2)
    ring
  · change 8 * δ ^ 2 * Real.sin x ^ 4 + 8 * δ * h δ x * Real.sin x * Real.cos x =
      4 * δ * (2 * δ * Real.sin x ^ 2 * Real.sin x ^ 2 +
        h δ x * (2 * Real.sin x ^ (2 - 1 : ℕ) * Real.cos x))
    norm_num
    ring

private lemma wave_equation (δ x : ℝ) :
    -deriv (deriv (wave δ)) x + pot δ x * wave δ x = wave δ x := by
  have hd (y : ℝ) : HasDerivAt (denom δ) (dPrime δ y) y := denom_prime δ y
  have hb (y : ℝ) : denom δ y ≠ 0 := (denom_pos δ y).ne'
  have hw : deriv (wave δ) =
      fun y => Real.cos y / denom δ y - Real.sin y * dPrime δ y / denom δ y ^ 2 := by
    funext y
    rw [show deriv (wave δ) y =
        (Real.cos y * denom δ y - Real.sin y * dPrime δ y) / denom δ y ^ 2
      from ((Real.hasDerivAt_sin y).div (hd y) (hb y)).deriv]
    field_simp [hb y]
  have hterm := ((Real.hasDerivAt_cos x).div (hd x) (hb x)).sub
    (((Real.hasDerivAt_sin x).fun_mul (dPrime_deriv δ x)).div
      ((hd x).pow 2) (pow_ne_zero 2 (hb x)))
  change HasDerivAt (fun y => Real.cos y / denom δ y -
    Real.sin y * dPrime δ y / denom δ y ^ 2) _ x at hterm
  rw [hw, hterm.deriv]
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  unfold pot wave dPrime
  field_simp [hb x]
  ring

private lemma wave_smooth (δ : ℝ) : ContDiff ℝ ⊤ (wave δ) := by
  unfold wave
  apply Real.contDiff_sin.div
  · unfold denom h
    fun_prop
  · exact fun x => (denom_pos δ x).ne'

private lemma pot_smooth (δ : ℝ) : ContDiff ℝ ⊤ (pot δ) := by
  have hd : ContDiff ℝ ⊤ (denom δ) := by unfold denom h; fun_prop
  have hh : ContDiff ℝ ⊤ (h δ) := by unfold h; fun_prop
  have hf : ContDiff ℝ ⊤ (fun x => h δ x / denom δ x) :=
    hh.div hd (fun x => (denom_pos δ x).ne')
  have hg : ContDiff ℝ ⊤ (fun x => 1 / denom δ x) :=
    contDiff_const.div hd (fun x => (denom_pos δ x).ne')
  unfold pot
  fun_prop

private lemma small_trig_product (x : ℝ) : |Real.sin x * Real.cos x| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ (Real.abs_sin_le_one x) (abs_nonneg _) (Real.abs_cos_le_one x)

private lemma wave_integrable (δ : ℝ) (hδ : 0 < δ) :
    Integrable (fun x => wave δ x ^ 2) := by
  have hdom := (integrable_inv_one_add_sq.const_mul (3 + 2 / δ ^ 2))
  refine hdom.mono' ((wave_smooth δ).continuous.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  set b := denom δ x
  set z := x - Real.sin x * Real.cos x
  have hB : b = 1 + δ ^ 2 * z ^ 2 := by dsimp [b, denom, h, z]; ring
  have hb : 0 < b := denom_pos δ x
  have hb₁ : 1 ≤ b := by
    rw [hB]
    exact le_add_of_nonneg_right (by positivity)
  have hs := Real.sin_sq_le_one x
  have ht : (Real.sin x * Real.cos x) ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (small_trig_product x) 2
  have hX : 1 + x ^ 2 ≤ 3 + 2 * z ^ 2 := by
    dsimp [z]
    nlinarith [sq_nonneg (x - 2 * (Real.sin x * Real.cos x))]
  have hC : δ ^ 2 * (1 + x ^ 2) ≤ (3 * δ ^ 2 + 2) * b := by
    have hh := mul_le_mul_of_nonneg_left hX (sq_nonneg δ)
    rw [hB]
    nlinarith [mul_nonneg (sq_nonneg δ) (mul_nonneg (sq_nonneg δ) (sq_nonneg z))]
  have hh : (1 + x ^ 2) ≤ (3 + 2 / δ ^ 2) * b := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hδ)).mp
    rw [← mul_assoc, show δ ^ 2 * (3 + 2 / δ ^ 2) = 3 * δ ^ 2 + 2 by
      field_simp [hδ.ne']]
    exact hC
  calc
    wave δ x ^ 2 ≤ 1 / b ^ 2 := by
      change (Real.sin x / b) ^ 2 ≤ _
      rw [div_pow]
      exact div_le_div_of_nonneg_right hs (sq_nonneg b)
    _ ≤ (3 + 2 / δ ^ 2) * (1 + x ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_pos hb) (by positivity), one_mul]
      have hbb : b ≤ b ^ 2 := by nlinarith
      exact hh.trans (mul_le_mul_of_nonneg_left hbb (by positivity))

private lemma potential_estimate (δ x : ℝ) (hδ : 0 ≤ δ) :
    |pot δ x| ≤ 16 * δ * |h δ x / denom δ x| +
      8 * δ ^ 2 * (4 * |h δ x / denom δ x| ^ 2 + 1 / denom δ x) := by
  let f := h δ x / denom δ x
  let g := 1 / denom δ x
  have hg : 0 ≤ g := div_nonneg zero_le_one (denom_pos δ x).le
  have h1 : |4 * f ^ 2 - g| ≤ 4 * |f| ^ 2 + g := by
    calc
      _ ≤ |4 * f ^ 2| + |g| := by simpa only [abs_neg, ← sub_eq_add_neg] using abs_add_le (4 * f ^ 2) (-g)
      _ = _ := by rw [abs_of_nonneg hg, abs_of_nonneg (by positivity : 0 ≤ 4 * f ^ 2), sq_abs]
  unfold pot
  change |(-16 * δ * Real.sin x * Real.cos x * f) +
      (8 * δ ^ 2 * Real.sin x ^ 4 * (4 * f ^ 2 - g))| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
  have hs := Real.abs_sin_le_one x
  have hc := Real.abs_cos_le_one x
  have hpow : |Real.sin x| ^ 4 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hs 4
  simp only [abs_neg, abs_of_nonneg hδ, abs_pow]
  norm_num only [abs_of_nonneg (show (0 : ℝ) ≤ 16 by norm_num),
    abs_of_nonneg (show (0 : ℝ) ≤ 8 by norm_num)]
  calc
    _ ≤ (16 * δ * 1 * 1 * |f| + 8 * δ ^ 2 * 1 * (4 * |f| ^ 2 + g)) := by gcongr
    _ = _ := by ring

private lemma scaled_potential (δ x r : ℝ) (hδ : 0 ≤ δ) (hr : 0 ≤ r)
    (hfr : r * |h δ x / denom δ x| ≤ 1) (hgr : r * (1 / denom δ x) ≤ 1)
    (hf : |h δ x / denom δ x| ≤ 1) :
    r * |pot δ x| ≤ 16 * δ + 40 * δ ^ 2 := by
  let f := |h δ x / denom δ x|
  let g := 1 / denom δ x
  have h2 : r * f ^ 2 ≤ 1 := by
    have hprod := mul_le_mul hfr hf (abs_nonneg _) zero_le_one
    simpa [f, pow_two, mul_assoc] using hprod
  calc
    _ ≤ r * (16 * δ * f + 8 * δ ^ 2 * (4 * f ^ 2 + g)) :=
      mul_le_mul_of_nonneg_left (potential_estimate δ x hδ) hr
    _ = 16 * δ * (r * f) + 8 * δ ^ 2 * (4 * (r * f ^ 2) + r * g) := by ring
    _ ≤ 16 * δ * 1 + 8 * δ ^ 2 * (4 * 1 + 1) := by gcongr
    _ = _ := by ring

private lemma scalar_bounds (δ x : ℝ) :
    |h δ x / denom δ x| ≤ 1 ∧ 1 / denom δ x ≤ 1 ∧
    |h δ x| * |h δ x / denom δ x| ≤ 1 ∧
    |h δ x| * (1 / denom δ x) ≤ 1 := by
  have hb := denom_pos δ x
  have hz : |h δ x| ≤ denom δ x := by
    unfold denom
    nlinarith [sq_nonneg (|h δ x| - 1), sq_abs (h δ x)]
  rw [abs_div, abs_of_pos hb]
  have hf : |h δ x| / denom δ x ≤ 1 := (div_le_one hb).mpr hz
  refine ⟨hf, (div_le_one hb).mpr ?_, ?_, ?_⟩
  · unfold denom
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [← mul_div_assoc, ← pow_two, sq_abs]
    apply (div_le_one hb).mpr
    unfold denom
    linarith
  · simpa only [← mul_div_assoc, mul_one] using hf

private lemma potential_small (δ x : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    |pot δ x| ≤ 56 * δ := by
  obtain ⟨hf, hg, _, _⟩ := scalar_bounds δ x
  have h := scaled_potential δ x 1 hδ₀ zero_le_one (by simpa using hf) (by simpa using hg) hf
  simp only [one_mul] at h
  have hsq := mul_le_mul_of_nonneg_left hδ₁ hδ₀
  nlinarith

private lemma potential_decays (δ : ℝ) (hδ : 0 < δ) :
    ∀ η : ℝ, 0 < η → ∃ R : ℝ, ∀ x, R ≤ |x| → |pot δ x| < η := by
  intro η hη
  let c := (16 * δ + 40 * δ ^ 2) / δ
  have hcp : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨2 + c / η, fun x hx => ?_⟩
  obtain ⟨hf, _, hfr, hgr⟩ := scalar_bounds δ x
  have hscaled := scaled_potential δ x |h δ x| hδ.le (abs_nonneg _) hfr hgr hf
  have hscaled' : |x - Real.sin x * Real.cos x| * |pot δ x| ≤ c := by
    apply (le_div_iff₀ hδ).mpr
    rw [h, abs_mul, abs_of_pos hδ] at hscaled
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hscaled
  have htri := abs_sub_abs_le_abs_sub x (Real.sin x * Real.cos x)
  have htr : |x| - 1 ≤ |x - Real.sin x * Real.cos x| := by
    linarith [small_trig_product x]
  have hstep : (|x| - 1) * |pot δ x| ≤ c :=
    (mul_le_mul_of_nonneg_right htr (abs_nonneg _)).trans hscaled'
  by_contra! hf'
  have hlarge : c < (|x| - 1) * η := by
    apply (div_lt_iff₀ hη).mp
    linarith
  have hX : 0 ≤ |x| - 1 := by
    have : 0 ≤ c / η := div_nonneg hcp hη.le
    linarith
  exact (not_lt_of_ge hstep) (hlarge.trans_le (mul_le_mul_of_nonneg_left hf' hX))

end EmbeddedBoundState

open EmbeddedBoundState in
theorem OMA.solution : type_of% @OMA.S_mo_443116.main := by
  intro ε hε
  let δ := min 1 (ε / 57)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε / 57 := min_le_right _ _
  refine ⟨pot δ, wave δ, pot_smooth δ, wave_smooth δ, ?_,
    potential_decays δ hδ, ?_, wave_integrable δ hδ, wave_equation δ⟩
  · intro x
    have hh := potential_small δ x hδ.le hδ₁
    linarith
  · refine ⟨Real.pi / 2, ?_⟩
    simp [wave, (denom_pos δ (Real.pi / 2)).ne']
