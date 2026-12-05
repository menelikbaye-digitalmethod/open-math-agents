import OMAStatements.S_mo_59256

-- (1) With w = x³ y'(x) ≠ 0, p = f'(y), s = f''(y): lhs - b² = -(p w² - Q w - p s / 2) / w and
-- (2 p w - Q)² - D = 4 p (p w² - Q w - p s / 2); solve the quadratic.
-- (2) Pick a root W (= W₊ or W₋) with W(y₀) ≠ 0; it is C¹ near y₀. Solve the autonomous system
-- (x, y)' = (1, W(y) / x³) by Picard-Lindelöf; the first coordinate is the identity, and (1)
-- gives the equation near x₀.

theorem OMA.S_mo_59256.hasDerivAt_fst' {α : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt α v t) : HasDerivAt (fun s => (α s).1) v.1 t := by
  have := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := α t)).comp_hasDerivAt t h
  exact this

theorem OMA.S_mo_59256.hasDerivAt_snd' {α : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt α v t) : HasDerivAt (fun s => (α s).2) v.2 t := by
  have := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := α t)).comp_hasDerivAt t h
  exact this

theorem OMA.S_mo_59256.const_on_Ioo (g : ℝ → ℝ) (c ε : ℝ)
    (h : ∀ t ∈ Set.Ioo (c - ε) (c + ε), HasDerivAt g 0 t) :
    ∀ t ∈ Set.Ioo (c - ε) (c + ε), g t = g c := by
  intro t ht
  have hc : c ∈ Set.Ioo (c - ε) (c + ε) := by
    constructor <;> linarith [ht.1, ht.2]
  have hsub : ∀ a b, a ∈ Set.Ioo (c - ε) (c + ε) → b ∈ Set.Ioo (c - ε) (c + ε) → a < b →
      g b = g a := by
    intro a b ha hb hab
    have hmem : ∀ s ∈ Set.Icc a b, s ∈ Set.Ioo (c - ε) (c + ε) := fun s hs =>
      ⟨by linarith [ha.1, hs.1], by linarith [hb.2, hs.2]⟩
    obtain ⟨d, _, hd⟩ := exists_hasDerivAt_eq_slope g (fun _ => (0 : ℝ)) hab
      (fun s hs => (h s (hmem s hs)).continuousAt.continuousWithinAt)
      (fun s hs => h s (hmem s (Set.Ioo_subset_Icc_self hs)))
    have := (div_eq_zero_iff.1 hd.symm).resolve_right (sub_ne_zero.2 hab.ne')
    linarith
  rcases lt_trichotomy t c with h1 | h1 | h1
  · exact (hsub t c ht hc h1).symm
  · rw [h1]
  · exact hsub c t hc ht h1

open OMA.S_mo_59256 in
theorem OMA.S_mo_59256.part1 (b : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (y : ℝ → ℝ) (x : ℝ)
    (hx : x ≠ 0) (hy : deriv y x ≠ 0) :
    (lhs f y x = b ^ 2 ↔
        (deriv f (y x) = 0 ∧ f (y x) = b ^ 2) ∨
        (deriv f (y x) ≠ 0 ∧ 0 ≤ disc b f (y x) ∧
          (x ^ 3 * deriv y x = rootP b f (y x) ∨ x ^ 3 * deriv y x = rootM b f (y x)))) := by
  have hf' : ContDiff ℝ (1 + 1) f := by
    rw [show (1 + 1 : WithTop ℕ∞) = 2 by norm_num]
    exact hf
  have hd1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 hf').2.2
  have hdiff : DifferentiableAt ℝ (deriv f) (y x) := hd1.differentiable (by norm_num) _
  have hsq : deriv (fun t => deriv f t ^ 2) (y x) =
      2 * deriv f (y x) * deriv (deriv f) (y x) := by
    rw [deriv_fun_pow' hdiff 2]
    simp [Finset.sum_range_succ]
    ring
  have hw : x ^ 3 * deriv y x ≠ 0 := mul_ne_zero (pow_ne_zero 3 hx) hy
  unfold lhs
  rw [hsq]
  unfold rootP rootM disc qCoef
  generalize x ^ 3 * deriv y x = w at hw ⊢
  generalize deriv f (y x) = p
  generalize deriv (deriv f) (y x) = s
  generalize f (y x) = F0
  have hid : F0 - w * p - 1 / 4 * (p ^ 2 - w⁻¹ * (2 * p * s)) - b ^ 2 =
      -(p * w ^ 2 - (F0 - p ^ 2 / 4 - b ^ 2) * w - p * s / 2) / w := by
    field_simp
    ring
  have hE : F0 - w * p - 1 / 4 * (p ^ 2 - w⁻¹ * (2 * p * s)) = b ^ 2 ↔
      p * w ^ 2 - (F0 - p ^ 2 / 4 - b ^ 2) * w - p * s / 2 = 0 := by
    rw [← sub_eq_zero, hid, div_eq_zero_iff, neg_eq_zero, or_iff_left hw]
  rw [hE]
  set Q := F0 - p ^ 2 / 4 - b ^ 2 with hQ
  by_cases hp : p = 0
  · subst hp
    simp only [zero_mul, zero_sub, zero_div, sub_zero, true_and, ne_eq, not_true_eq_false,
      false_and, or_false]
    constructor
    · intro h
      have : Q = 0 := by
        have h2 : Q * w = 0 := by linarith
        exact (mul_eq_zero.1 h2).resolve_right hw
      rw [hQ] at this
      linarith
    · intro h
      have : Q = 0 := by rw [hQ]; linarith
      rw [this]
      ring
  · have hp2 : (2 * p) ≠ 0 := mul_ne_zero two_ne_zero hp
    have hkey : p * w ^ 2 - Q * w - p * s / 2 = 0 ↔
        (2 * p * w - Q) ^ 2 = Q ^ 2 + 2 * p ^ 2 * s := by
      constructor
      · intro h
        linear_combination (4 * p) * h
      · intro h
        have h2 : (4 * p) * (p * w ^ 2 - Q * w - p * s / 2) = 0 := by linear_combination h
        exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero four_ne_zero hp)
    rw [hkey]
    simp only [hp, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    constructor
    · intro h
      have hD : 0 ≤ Q ^ 2 + 2 * p ^ 2 * s := by rw [← h]; positivity
      refine ⟨hD, ?_⟩
      have hs := Real.sq_sqrt hD
      have : (2 * p * w - Q) ^ 2 = (Real.sqrt (Q ^ 2 + 2 * p ^ 2 * s)) ^ 2 := by rw [hs, h]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h3 | h3
      · left
        field_simp
        linarith
      · right
        field_simp
        linarith
    · rintro ⟨hD, h | h⟩
      · have : 2 * p * w - Q = Real.sqrt (Q ^ 2 + 2 * p ^ 2 * s) := by
          rw [h]
          field_simp
          ring
        rw [this, Real.sq_sqrt hD]
      · have : 2 * p * w - Q = -Real.sqrt (Q ^ 2 + 2 * p ^ 2 * s) := by
          rw [h]
          field_simp
          ring
        rw [this, neg_sq, Real.sq_sqrt hD]

open OMA.S_mo_59256 in
theorem OMA.solution : type_of% @OMA.S_mo_59256.main := by
  intro b
  refine ⟨fun f hf y x hx hy => OMA.S_mo_59256.part1 b f hf y x hx hy, ?_⟩
  intro f hf x₀ y₀ hx₀ hp₀ hD₀
  have hf' : ContDiff ℝ (2 + 1) f := by
    rw [show (2 + 1 : WithTop ℕ∞) = 3 by norm_num]
    exact hf
  have hd2 : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.1 hf').2.2
  have hd2' : ContDiff ℝ (1 + 1) (deriv f) := by
    rw [show (1 + 1 : WithTop ℕ∞) = 2 by norm_num]
    exact hd2
  have hdd1 : ContDiff ℝ 1 (deriv (deriv f)) := (contDiff_succ_iff_deriv.1 hd2').2.2
  have hd1 : ContDiff ℝ 1 (deriv f) := hd2.of_le (by norm_num)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hQc : ContDiff ℝ 1 (qCoef b f) := by
    unfold qCoef
    exact (hf1.sub ((hd1.pow 2).div_const 4)).sub contDiff_const
  have hDc : ContDiff ℝ 1 (disc b f) := by
    unfold disc
    exact (hQc.pow 2).add ((contDiff_const.mul (hd1.pow 2)).mul hdd1)
  have hsqrt : ContDiffAt ℝ 1 (fun t => Real.sqrt (disc b f t)) y₀ :=
    hDc.contDiffAt.sqrt hD₀.ne'
  have hPc : ContDiffAt ℝ 1 (rootP b f) y₀ := by
    unfold rootP
    exact (hQc.contDiffAt.add hsqrt).div (contDiffAt_const.mul hd1.contDiffAt)
      (mul_ne_zero two_ne_zero hp₀)
  have hMc : ContDiffAt ℝ 1 (rootM b f) y₀ := by
    unfold rootM
    exact (hQc.contDiffAt.sub hsqrt).div (contDiffAt_const.mul hd1.contDiffAt)
      (mul_ne_zero two_ne_zero hp₀)
  obtain ⟨W, hWc, hW0, hWroot⟩ : ∃ W : ℝ → ℝ, ContDiffAt ℝ 1 W y₀ ∧ W y₀ ≠ 0 ∧
      ∀ t, W t = rootP b f t ∨ W t = rootM b f t := by
    by_cases h : rootP b f y₀ = 0
    · refine ⟨rootM b f, hMc, ?_, fun t => Or.inr rfl⟩
      intro h2
      have hs : 0 < Real.sqrt (disc b f y₀) := Real.sqrt_pos.2 hD₀
      unfold rootP at h
      unfold rootM at h2
      rw [div_eq_zero_iff] at h h2
      rcases h with h | h
      · rcases h2 with h2 | h2
        · linarith
        · exact mul_ne_zero two_ne_zero hp₀ h2
      · exact mul_ne_zero two_ne_zero hp₀ h
    · exact ⟨rootP b f, hPc, h, fun t => Or.inl rfl⟩
  let F : ℝ × ℝ → ℝ × ℝ := fun q => (1, W q.2 / q.1 ^ 3)
  have hFc : ContDiffAt ℝ 1 F (x₀, y₀) := by
    refine contDiffAt_const.prodMk ?_
    exact (ContDiffAt.comp (x := (x₀, y₀)) (g := W) hWc contDiffAt_snd).div
      (contDiffAt_fst.pow 3) (pow_ne_zero 3 hx₀)
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    hFc.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ x₀
  have hfst : ∀ t ∈ Set.Ioo (x₀ - ε) (x₀ + ε), (α t).1 = t := by
    have := const_on_Ioo (fun t => (α t).1 - t) x₀ ε (fun t ht => by
      have h1 := hasDerivAt_fst' (hα t ht)
      have h2 := h1.sub (hasDerivAt_id t)
      simp only [F, sub_self] at h2
      exact h2)
    intro t ht
    have h3 := this t ht
    simp only [hα0, sub_self] at h3
    linarith
  let y : ℝ → ℝ := fun t => (α t).2
  have hyd : ∀ t ∈ Set.Ioo (x₀ - ε) (x₀ + ε), HasDerivAt y (W (y t) / t ^ 3) t := by
    intro t ht
    have := hasDerivAt_snd' (hα t ht)
    simp only [F, hfst t ht] at this
    exact this
  have hx₀mem : x₀ ∈ Set.Ioo (x₀ - ε) (x₀ + ε) := ⟨by linarith, by linarith⟩
  have hyc : ContinuousAt y x₀ := (hyd x₀ hx₀mem).continuousAt
  have hy0 : y x₀ = y₀ := by simp [y, hα0]
  have hev : ∀ᶠ t in nhds x₀, W (y t) ≠ 0 ∧ deriv f (y t) ≠ 0 ∧ 0 < disc b f (y t) ∧ t ≠ 0 := by
    have e1 : ∀ᶠ t in nhds x₀, W (y t) ≠ 0 := by
      have hc : ContinuousAt (fun t => W (y t)) x₀ :=
        ContinuousAt.comp (g := W) (by rw [hy0]; exact hWc.continuousAt) hyc
      exact hc.eventually_ne (by show W (y x₀) ≠ 0; rw [hy0]; exact hW0)
    have e2 : ∀ᶠ t in nhds x₀, deriv f (y t) ≠ 0 := by
      have hc : ContinuousAt (fun t => deriv f (y t)) x₀ :=
        ContinuousAt.comp (g := deriv f) hd1.continuous.continuousAt hyc
      exact hc.eventually_ne (by show deriv f (y x₀) ≠ 0; rw [hy0]; exact hp₀)
    have e3 : ∀ᶠ t in nhds x₀, 0 < disc b f (y t) := by
      have hc : ContinuousAt (fun t => disc b f (y t)) x₀ :=
        ContinuousAt.comp (g := disc b f) hDc.continuous.continuousAt hyc
      exact hc.eventually (lt_mem_nhds (by show 0 < disc b f (y x₀); rw [hy0]; exact hD₀))
    have e4 : ∀ᶠ t in nhds x₀, t ≠ 0 := continuousAt_id.eventually_ne hx₀
    filter_upwards [e1, e2, e3, e4] with t h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨y, hy0, min ε δ, lt_min hε hδ, ?_⟩
  intro t ht
  have htε : t ∈ Set.Ioo (x₀ - ε) (x₀ + ε) :=
    ⟨by linarith [ht.1, min_le_left ε δ], by linarith [ht.2, min_le_left ε δ]⟩
  have htδ : dist t x₀ < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_right ε δ]
  obtain ⟨hW, hp, hD, ht0⟩ := hδs htδ
  have hder := hyd t htε
  have hdy : deriv y t = W (y t) / t ^ 3 := hder.deriv
  have hdy0 : deriv y t ≠ 0 := by
    rw [hdy]
    exact div_ne_zero hW (pow_ne_zero 3 ht0)
  refine ⟨hder.differentiableAt, hdy0, ?_⟩
  have hw : t ^ 3 * deriv y t = W (y t) := by
    rw [hdy]
    field_simp
  refine (OMA.S_mo_59256.part1 b f (hf.of_le (by norm_num)) y t ht0 hdy0).2 (Or.inr ⟨hp, hD.le, ?_⟩)
  rw [hw]
  exact hWroot (y t)
