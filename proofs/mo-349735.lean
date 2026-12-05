import OMAStatements.S_mo_349735

private lemma card_int_le_floor_add_one (S : Finset ℤ) (D : ℝ)
    (hdiam : ∀ a ∈ S, ∀ b ∈ S, |(a : ℝ) - (b : ℝ)| ≤ D) :
    S.card ≤ ⌊D⌋₊ + 1 := by
  by_cases hS : S.Nonempty
  · let a₀ : ℤ := S.min' hS
    have ha₀ : a₀ ∈ S := Finset.min'_mem S hS
    have hsub : S ⊆ Finset.Icc a₀ (a₀ + (⌊D⌋₊ : ℤ)) := by
      intro a ha
      rw [Finset.mem_Icc]
      have hle : a₀ ≤ a := Finset.min'_le S a ha
      refine ⟨hle, ?_⟩
      have hdiff : (a : ℝ) - (a₀ : ℝ) ≤ D :=
        (le_abs_self _).trans (hdiam a ha a₀ ha₀)
      have hnonneg : 0 ≤ a - a₀ := sub_nonneg.mpr hle
      lift (a - a₀) to ℕ using hnonneg with n hn
      have hn_le : n ≤ ⌊D⌋₊ := by
        apply Nat.le_floor
        have : ((n : ℤ) : ℝ) = (a : ℝ) - (a₀ : ℝ) := by
          rw [hn]
          push_cast
          rfl
        simpa using this.le.trans hdiff
      omega
    calc S.card ≤ (Finset.Icc a₀ (a₀ + (⌊D⌋₊ : ℤ))).card := Finset.card_le_card hsub
      _ = (a₀ + (⌊D⌋₊ : ℤ) + 1 - a₀).toNat := Int.card_Icc _ _
      _ = ⌊D⌋₊ + 1 := by omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

private lemma card_le_of_fiber_diam (S : Finset GaussianInt) (B : ℕ) (D : ℝ)
    (p₁ p₂ : GaussianInt → ℤ)
    (hinj : ∀ x y, p₁ x = p₁ y → p₂ x = p₂ y → x = y)
    (hp₁ : ∀ x ∈ S, p₁ x ∈ Finset.Icc (-(B : ℤ)) (B : ℤ))
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, p₁ x = p₁ y → |(p₂ x : ℝ) - (p₂ y : ℝ)| ≤ D) :
    S.card ≤ (2 * B + 1) * (⌊D⌋₊ + 1) := by
  classical
  let I : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hIcard : I.card = 2 * B + 1 := by
    rw [Int.card_Icc]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hp₁]
  calc ∑ b ∈ I, (S.filter (fun x => p₁ x = b)).card
      ≤ I.card • (⌊D⌋₊ + 1) := by
        apply Finset.sum_le_card_nsmul
        intro b _
        let F := S.filter (fun x => p₁ x = b)
        have hcard_eq : F.card = (F.image p₂).card := by
          symm
          apply Finset.card_image_of_injOn
          intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_filter] at hx hy
          exact hinj x y (hx.2.trans hy.2.symm) hxy
        rw [hcard_eq]
        apply card_int_le_floor_add_one _ D
        intro a ha c hc
        rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hc with ⟨y, hy, rfl⟩
        rw [Finset.mem_filter] at hx hy
        exact hdiam x hx.1 y hy.1 (hx.2.trans hy.2.symm)
    _ = (2 * B + 1) * (⌊D⌋₊ + 1) := by
        rw [smul_eq_mul, hIcard]

private lemma gaussianInt_coe_mul_re (x : GaussianInt) (w : ℂ) :
    ((x : ℂ) * w).re = (x.re : ℝ) * w.re - (x.im : ℝ) * w.im := by
  rw [Complex.mul_re]
  simp

private lemma mem_annulus_coords {T : ℝ} {x : GaussianInt}
    (hx : x ∈ OMA.S_mo_349735.annulus T) :
    x.re ∈ Finset.Icc (-(⌊2 * T⌋₊ : ℤ)) (⌊2 * T⌋₊ : ℤ) ∧
    x.im ∈ Finset.Icc (-(⌊2 * T⌋₊ : ℤ)) (⌊2 * T⌋₊ : ℤ) := by
  unfold OMA.S_mo_349735.annulus at hx
  rw [Finset.mem_filter] at hx
  rcases Finset.mem_image.mp hx.1 with ⟨p, hp, rfl⟩
  exact Finset.mem_product.mp hp

theorem OMA.solution : type_of% @OMA.S_mo_349735.main := by
  intro T₁ T₂ M k _hT₁ hT₂ _hM hk
  unfold OMA.S_mo_349735.count
  apply Finset.sum_le_card_nsmul
  intro z hz
  have hz_norm : T₂ < ‖(z : ℂ)‖ := by
    unfold OMA.S_mo_349735.annulus at hz
    exact (Finset.mem_filter.mp hz).2.1
  let w : ℂ := (z : ℂ) ^ k
  have hk_ne : k ≠ 0 := by omega
  have hT₂k_pos : 0 < T₂ ^ k := pow_pos hT₂ k
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hw_gt : T₂ ^ k < ‖w‖ := by
    change T₂ ^ k < ‖(z : ℂ) ^ k‖
    rw [norm_pow]
    exact pow_lt_pow_left₀ hz_norm hT₂.le hk_ne
  have hmax : T₂ ^ k / Real.sqrt 2 < |w.re| ∨ T₂ ^ k / Real.sqrt 2 < |w.im| := by
    by_contra h
    push Not at h
    rcases h with ⟨hre, him⟩
    have hsq_re : w.re ^ 2 ≤ (T₂ ^ k) ^ 2 / 2 := by
      have h1 : |w.re| ^ 2 ≤ (T₂ ^ k / Real.sqrt 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hre 2
      rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
      exact h1
    have hsq_im : w.im ^ 2 ≤ (T₂ ^ k) ^ 2 / 2 := by
      have h1 : |w.im| ^ 2 ≤ (T₂ ^ k / Real.sqrt 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) him 2
      rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
      exact h1
    have hnorm_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hlt_sq : (T₂ ^ k) ^ 2 < ‖w‖ ^ 2 :=
      pow_lt_pow_left₀ hw_gt hT₂k_pos.le (by norm_num)
    linarith
  let D : ℝ := 2 * Real.sqrt 2 * M / T₂ ^ k
  have hbound : ∀ (t c : ℝ), T₂ ^ k / Real.sqrt 2 < |c| → |t| * |c| ≤ 2 * M → |t| ≤ D := by
    intro t c hc htc
    have hpos : 0 < T₂ ^ k / Real.sqrt 2 := div_pos hT₂k_pos hsqrt2_pos
    have h1 : |t| * (T₂ ^ k / Real.sqrt 2) ≤ 2 * M :=
      (mul_le_mul_of_nonneg_left hc.le (abs_nonneg t)).trans htc
    have h2 : |t| ≤ 2 * M / (T₂ ^ k / Real.sqrt 2) := (le_div_iff₀ hpos).mpr h1
    have heq : 2 * M / (T₂ ^ k / Real.sqrt 2) = D := by
      dsimp [D]
      field_simp
    exact heq ▸ h2
  rcases hmax with hre | him
  · apply card_le_of_fiber_diam _ ⌊2 * T₁⌋₊ D (fun x => x.im) (fun x => x.re)
    · intro x y him_eq hre_eq
      exact Zsqrtd.ext hre_eq him_eq
    · intro x hx
      exact (mem_annulus_coords (Finset.mem_filter.mp hx).1).2
    · intro x hx y hy him_eq
      have hxM : |((x : ℂ) * w).re| ≤ M := (Finset.mem_filter.mp hx).2
      have hyM : |((y : ℂ) * w).re| ≤ M := (Finset.mem_filter.mp hy).2
      rw [gaussianInt_coe_mul_re] at hxM hyM
      apply hbound _ w.re hre
      rw [← abs_mul]
      have hdiff : ((x.re : ℝ) - (y.re : ℝ)) * w.re =
          ((x.re : ℝ) * w.re - (x.im : ℝ) * w.im) -
          ((y.re : ℝ) * w.re - (y.im : ℝ) * w.im) := by
        rw [him_eq]
        ring
      rw [hdiff]
      exact (abs_sub _ _).trans (by linarith)
  · apply card_le_of_fiber_diam _ ⌊2 * T₁⌋₊ D (fun x => x.re) (fun x => x.im)
    · intro x y hre_eq him_eq
      exact Zsqrtd.ext hre_eq him_eq
    · intro x hx
      exact (mem_annulus_coords (Finset.mem_filter.mp hx).1).1
    · intro x hx y hy hre_eq
      have hxM : |((x : ℂ) * w).re| ≤ M := (Finset.mem_filter.mp hx).2
      have hyM : |((y : ℂ) * w).re| ≤ M := (Finset.mem_filter.mp hy).2
      rw [gaussianInt_coe_mul_re] at hxM hyM
      apply hbound _ w.im him
      rw [← abs_mul, ← abs_neg]
      have hdiff : -(((x.im : ℝ) - (y.im : ℝ)) * w.im) =
          ((x.re : ℝ) * w.re - (x.im : ℝ) * w.im) -
          ((y.re : ℝ) * w.re - (y.im : ℝ) * w.im) := by
        rw [hre_eq]
        ring
      rw [hdiff]
      exact (abs_sub _ _).trans (by linarith)
