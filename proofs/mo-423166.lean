import OMAStatements.S_mo_423166

open OMA.S_mo_423166

noncomputable section

private lemma u_mul_u : u * u = 1 := by
  simp only [u, ← map_mul, ← ofAdd_add]
  have : (1 : ZMod 2) + 1 = 0 := by decide
  rw [this, ofAdd_zero, map_one]

private lemma v_mul_v : v * v = 1 := by
  simp only [v, ← map_mul, ← ofAdd_add]
  have : (1 : ZMod 2) + 1 = 0 := by decide
  rw [this, ofAdd_zero, map_one]

private lemma u_inv : u⁻¹ = u := inv_eq_of_mul_eq_one_right u_mul_u
private lemma v_inv : v⁻¹ = v := inv_eq_of_mul_eq_one_right v_mul_v

private lemma zmod2_cases (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd 1 := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h x.toAdd with h0 | h1
  · left; exact toAdd_eq_zero.mp h0
  · right; exact congrArg Multiplicative.ofAdd h1

private lemma mult_ofAdd_one_sq :
    Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by
  rw [← ofAdd_add]
  have : (1 : ZMod 2) + 1 = 0 := by decide
  rw [this, ofAdd_zero]

private lemma mult_ofAdd_one_ne_one :
    Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by
  intro h
  have : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h
  revert this; decide

private def f0 : Multiplicative (ZMod 2) →* DihedralGroup 0 where
  toFun x := if x = 1 then 1 else DihedralGroup.sr 0
  map_one' := by simp
  map_mul' x y := by
    rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl
    · simp
    · simp
    · simp
    · simp [mult_ofAdd_one_sq, DihedralGroup.sr_mul_sr]

private def f1 : Multiplicative (ZMod 2) →* DihedralGroup 0 where
  toFun x := if x = 1 then 1 else DihedralGroup.sr 1
  map_one' := by simp
  map_mul' x y := by
    rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl
    · simp
    · simp
    · simp
    · simp [mult_ofAdd_one_sq, DihedralGroup.sr_mul_sr]

private def φ : Γ →* DihedralGroup 0 := Monoid.Coprod.lift f0 f1

private lemma φ_u : φ u = DihedralGroup.sr 0 := by
  simp [φ, u, f0]

private lemma φ_v : φ v = DihedralGroup.sr 1 := by
  simp [φ, v, f1]

private lemma u_conj_uv_zpow (k : ℤ) : u * (u * v) ^ k = (u * v) ^ (-k) * u := by
  have h1 : u * (u * v) * u⁻¹ = (u * v)⁻¹ := by
    rw [u_inv]
    calc u * (u * v) * u = (u * u) * v * u := by group
    _ = v * u := by rw [u_mul_u, one_mul]
    _ = (u * v)⁻¹ := by rw [mul_inv_rev, u_inv, v_inv]
  have h2 : u * (u * v) ^ k * u⁻¹ = ((u * v)⁻¹) ^ k := by
    rw [← conj_zpow, h1]
  rw [inv_zpow, ← zpow_neg] at h2
  calc u * (u * v) ^ k = u * (u * v) ^ k * u⁻¹ * u := by group
  _ = (u * v) ^ (-k) * u := by rw [h2]

private def z0ToInt (k : ZMod 0) : ℤ := k
private def intToZ0 (k : ℤ) : ZMod 0 := k

private def ψ : DihedralGroup 0 →* Γ where
  toFun
    | .r k => (u * v) ^ z0ToInt k
    | .sr k => u * (u * v) ^ z0ToInt k
  map_one' := by
    change (u * v) ^ (0 : ℤ) = 1
    simp
  map_mul' x y := by
    cases x with
    | r i =>
      cases y with
      | r j =>
        change (u * v) ^ (z0ToInt i + z0ToInt j) = (u * v) ^ z0ToInt i * (u * v) ^ z0ToInt j
        exact zpow_add (u * v) (z0ToInt i) (z0ToInt j)
      | sr j =>
        change u * (u * v) ^ (z0ToInt j - z0ToInt i) =
          (u * v) ^ z0ToInt i * (u * (u * v) ^ z0ToInt j)
        have h : (u * v) ^ z0ToInt i * u = u * (u * v) ^ (-z0ToInt i) := by
          simpa using (u_conj_uv_zpow (-z0ToInt i)).symm
        calc u * (u * v) ^ (z0ToInt j - z0ToInt i)
            = u * (u * v) ^ (-z0ToInt i + z0ToInt j) := by rw [sub_eq_neg_add]
          _ = u * ((u * v) ^ (-z0ToInt i) * (u * v) ^ z0ToInt j) := by rw [zpow_add]
          _ = (u * (u * v) ^ (-z0ToInt i)) * (u * v) ^ z0ToInt j := by group
          _ = (u * v) ^ z0ToInt i * u * (u * v) ^ z0ToInt j := by rw [h]
          _ = (u * v) ^ z0ToInt i * (u * (u * v) ^ z0ToInt j) := by group
    | sr i =>
      cases y with
      | r j =>
        change u * (u * v) ^ (z0ToInt i + z0ToInt j) =
          (u * (u * v) ^ z0ToInt i) * (u * v) ^ z0ToInt j
        rw [zpow_add]; group
      | sr j =>
        change (u * v) ^ (z0ToInt j - z0ToInt i) =
          (u * (u * v) ^ z0ToInt i) * (u * (u * v) ^ z0ToInt j)
        calc (u * v) ^ (z0ToInt j - z0ToInt i)
            = (u * v) ^ (-z0ToInt i + z0ToInt j) := by rw [sub_eq_neg_add]
          _ = (u * v) ^ (-z0ToInt i) * (u * v) ^ z0ToInt j := by rw [zpow_add]
          _ = (u * v) ^ (-z0ToInt i) * (u * u) * (u * v) ^ z0ToInt j := by rw [u_mul_u, mul_one]
          _ = ((u * v) ^ (-z0ToInt i) * u) * (u * (u * v) ^ z0ToInt j) := by group
          _ = (u * (u * v) ^ z0ToInt i) * (u * (u * v) ^ z0ToInt j) := by rw [← u_conj_uv_zpow]

private def gammaEquiv : Γ ≃* DihedralGroup 0 where
  toFun := φ
  invFun := ψ
  map_mul' := φ.map_mul
  left_inv x := by
    change (ψ.comp φ) x = MonoidHom.id Γ x
    congr 1
    apply Monoid.Coprod.hom_ext <;> apply MonoidHom.ext <;> intro a
    · rcases zmod2_cases a with rfl | rfl
      · simp
      · change ψ (φ u) = u
        rw [φ_u]
        change u * (u * v) ^ (0 : ℤ) = u
        simp
    · rcases zmod2_cases a with rfl | rfl
      · simp
      · change ψ (φ v) = v
        rw [φ_v]
        change u * (u * v) ^ (1 : ℤ) = v
        simp [← mul_assoc, u_mul_u]
  right_inv x := by
    have huv : φ (u * v) = DihedralGroup.r 1 := by
      rw [map_mul, φ_u, φ_v, DihedralGroup.sr_mul_sr]; simp
    have hpow : ∀ k : ℤ, DihedralGroup.r (intToZ0 k) = (DihedralGroup.r (1 : ZMod 0)) ^ k := by
      intro k
      induction k using Int.induction_on with
      | zero => exact DihedralGroup.one_def.symm
      | succ n ih =>
        have h1 : intToZ0 (n + 1) = intToZ0 n + 1 := rfl
        rw [h1, zpow_add, zpow_one, ← ih, DihedralGroup.r_mul_r]
      | pred n ih =>
        have h1 : intToZ0 (-n - 1) = intToZ0 (-n) + (-1 : ZMod 0) := rfl
        rw [h1, zpow_sub, zpow_one, ← ih, DihedralGroup.inv_r, DihedralGroup.r_mul_r]
    cases x with
    | r k =>
      change φ ((u * v) ^ z0ToInt k) = DihedralGroup.r k
      rw [map_zpow, huv, ← hpow]
      rfl
    | sr k =>
      change φ (u * (u * v) ^ z0ToInt k) = DihedralGroup.sr k
      rw [map_mul, φ_u, map_zpow, huv, ← hpow, DihedralGroup.sr_mul_r]
      simp [intToZ0, z0ToInt]

private def r0 (k : ℤ) : Γ := gammaEquiv.symm (DihedralGroup.r (intToZ0 k))
private def sr0 (k : ℤ) : Γ := gammaEquiv.symm (DihedralGroup.sr (intToZ0 k))

private def dihedralSumEquiv : Γ ≃ ℤ ⊕ ℤ where
  toFun x := match gammaEquiv x with
    | .r k => Sum.inl (z0ToInt k)
    | .sr k => Sum.inr (z0ToInt k)
  invFun
    | Sum.inl k => r0 k
    | Sum.inr k => sr0 k
  left_inv x := by
    cases hx : gammaEquiv x with
    | r k =>
      have : x = gammaEquiv.symm (DihedralGroup.r k) := by rw [← hx, gammaEquiv.symm_apply_apply]
      rw [this]
      dsimp
      rw [gammaEquiv.apply_symm_apply]
      simp [r0, intToZ0, z0ToInt]
    | sr k =>
      have : x = gammaEquiv.symm (DihedralGroup.sr k) := by rw [← hx, gammaEquiv.symm_apply_apply]
      rw [this]
      dsimp
      rw [gammaEquiv.apply_symm_apply]
      simp [sr0, intToZ0, z0ToInt]
  right_inv x := by
    cases x with
    | inl k => simp [r0, z0ToInt, intToZ0]
    | inr k => simp [sr0, z0ToInt, intToZ0]

private lemma u_inv_mul_r0 (k : ℤ) : u⁻¹ * r0 k = sr0 k := by
  apply gammaEquiv.injective
  simp only [u_inv, r0, sr0, map_mul, gammaEquiv.apply_symm_apply]
  change φ u * DihedralGroup.r (intToZ0 k) = DihedralGroup.sr (intToZ0 k)
  rw [φ_u, DihedralGroup.sr_mul_r, zero_add]

private lemma u_inv_mul_sr0 (k : ℤ) : u⁻¹ * sr0 k = r0 k := by
  apply gammaEquiv.injective
  simp only [u_inv, r0, sr0, map_mul, gammaEquiv.apply_symm_apply]
  change φ u * DihedralGroup.sr (intToZ0 k) = DihedralGroup.r (intToZ0 k)
  rw [φ_u, DihedralGroup.sr_mul_sr, sub_zero]

private lemma v_inv_mul_r0 (k : ℤ) : v⁻¹ * r0 k = sr0 (k + 1) := by
  apply gammaEquiv.injective
  simp only [v_inv, r0, sr0, map_mul, gammaEquiv.apply_symm_apply]
  change φ v * DihedralGroup.r (intToZ0 k) = DihedralGroup.sr (intToZ0 (k + 1))
  rw [φ_v, DihedralGroup.sr_mul_r]
  congr 1
  change (1 : ℤ) + k = k + 1
  ring

private lemma v_inv_mul_sr0 (k : ℤ) : v⁻¹ * sr0 k = r0 (k - 1) := by
  apply gammaEquiv.injective
  simp only [v_inv, r0, sr0, map_mul, gammaEquiv.apply_symm_apply]
  change φ v * DihedralGroup.sr (intToZ0 k) = DihedralGroup.r (intToZ0 (k - 1))
  rw [φ_v, DihedralGroup.sr_mul_sr]
  rfl

private lemma leftReg_apply (g : Γ) (f : lp (fun _ : Γ => ℂ) 2) (x : Γ) :
    leftReg g f x = f (g⁻¹ * x) := rfl

private lemma op_apply (a b : ℂ) (f : lp (fun _ : Γ => ℂ) 2) (x : Γ) :
    (a • leftReg u + b • leftReg v + 1) f x = a * f (u⁻¹ * x) + b * f (v⁻¹ * x) + f x := by
  change (a • leftReg u) f x + (b • leftReg v) f x +
    (1 : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2) f x = _
  simp only [smul_apply, one_apply_eq_self, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, leftReg_apply]

private lemma normSq_add_normSq_le (z₁ z₂ w₀ w₁ : ℂ) :
    let P := 1 + (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) / 2
    let D := ‖1 - z₁ * z₂‖ ^ 2
    let lam := P + Real.sqrt (P ^ 2 - D)
    D ≤ P ^ 2 ∧
    ‖w₀ + z₁ * w₁‖ ^ 2 + ‖z₂ * w₀ + w₁‖ ^ 2 ≤ lam * (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2) := by
  intro P D lam
  have hPD : P ^ 2 - D = ((‖z₁‖ ^ 2 - ‖z₂‖ ^ 2) / 2) ^ 2 + ‖z₁ + star z₂‖ ^ 2 := by
    simp only [P, D, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hDle : D ≤ P ^ 2 := by
    linarith [sq_nonneg ((‖z₁‖ ^ 2 - ‖z₂‖ ^ 2) / 2), sq_nonneg ‖z₁ + star z₂‖]
  refine ⟨hDle, ?_⟩
  set α := lam - 1 - ‖z₂‖ ^ 2
  set β := lam - 1 - ‖z₁‖ ^ 2
  set c := z₁ + star z₂
  have hrad : Real.sqrt (P ^ 2 - D) ^ 2 = P ^ 2 - D := Real.sq_sqrt (sub_nonneg.mpr hDle)
  have hsum : α + β = 2 * Real.sqrt (P ^ 2 - D) := by dsimp [α, β, lam, P]; ring
  have hαβ : α * β = ‖c‖ ^ 2 := by
    have h1 : α * β = (lam - P) ^ 2 - ((‖z₁‖ ^ 2 - ‖z₂‖ ^ 2) / 2) ^ 2 := by dsimp [α, β, P]; ring
    have h2 : lam - P = Real.sqrt (P ^ 2 - D) := by dsimp [lam]; ring
    rw [h1, h2, hrad, hPD]; ring
  have hsum_nn : 0 ≤ α + β := by rw [hsum]; positivity
  have hmul_nn : 0 ≤ α * β := by rw [hαβ]; positivity
  have hα_nn : 0 ≤ α := by nlinarith
  have hβ_nn : 0 ≤ β := by nlinarith
  have hquad : lam * (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2) - (‖w₀ + z₁ * w₁‖ ^ 2 + ‖z₂ * w₀ + w₁‖ ^ 2) =
      α * ‖w₀‖ ^ 2 - 2 * (star w₀ * c * w₁).re + β * ‖w₁‖ ^ 2 := by
    dsimp [α, β, c]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  suffices h : 0 ≤ α * ‖w₀‖ ^ 2 - 2 * (star w₀ * c * w₁).re + β * ‖w₁‖ ^ 2 by linarith
  rcases eq_or_lt_of_le hα_nn with hα0 | hαpos
  · have hc0 : c = 0 := by
      have : ‖c‖ ^ 2 = 0 := by rw [← hαβ, ← hα0, zero_mul]
      simpa using this
    simp [← hα0, hc0]
    positivity
  · have hid : α * (α * ‖w₀‖ ^ 2 - 2 * (star w₀ * c * w₁).re + β * ‖w₁‖ ^ 2) =
        ‖(α : ℂ) * w₀ - c * w₁‖ ^ 2 := by
      have hαβ' : α * β = c.re ^ 2 + c.im ^ 2 := by
        simpa [Complex.sq_norm, Complex.normSq_apply, ← sq] using hαβ
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      linear_combination (w₁.re ^ 2 + w₁.im ^ 2) * hαβ'
    have hnn : 0 ≤ α * (α * ‖w₀‖ ^ 2 - 2 * (star w₀ * c * w₁).re + β * ‖w₁‖ ^ 2) := by
      rw [hid]; positivity
    exact nonneg_of_mul_nonneg_right hnn hαpos

private lemma normSq_add_normSq_attained (z₁ z₂ : ℂ) :
    let P := 1 + (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) / 2
    let D := ‖1 - z₁ * z₂‖ ^ 2
    let lam := P + Real.sqrt (P ^ 2 - D)
    ∃ w₀ w₁ : ℂ, ‖w₀‖ ^ 2 + ‖w₁‖ ^ 2 = 1 ∧
      ‖w₀ + z₁ * w₁‖ ^ 2 + ‖z₂ * w₀ + w₁‖ ^ 2 = lam := by
  intro P D lam
  have hPD : P ^ 2 - D = ((‖z₁‖ ^ 2 - ‖z₂‖ ^ 2) / 2) ^ 2 + ‖z₁ + star z₂‖ ^ 2 := by
    simp only [P, D, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hDle : D ≤ P ^ 2 := by
    linarith [sq_nonneg ((‖z₁‖ ^ 2 - ‖z₂‖ ^ 2) / 2), sq_nonneg ‖z₁ + star z₂‖]
  set α := lam - 1 - ‖z₂‖ ^ 2
  set β := lam - 1 - ‖z₁‖ ^ 2
  set c := z₁ + star z₂
  have hrad : Real.sqrt (P ^ 2 - D) ^ 2 = P ^ 2 - D := Real.sq_sqrt (sub_nonneg.mpr hDle)
  have hsum : α + β = 2 * Real.sqrt (P ^ 2 - D) := by dsimp [α, β, lam, P]; ring
  have hαβ : α * β = ‖c‖ ^ 2 := by
    have h1 : α * β = (lam - P) ^ 2 - ((‖z₁‖ ^ 2 - ‖z₂‖ ^ 2) / 2) ^ 2 := by dsimp [α, β, P]; ring
    have h2 : lam - P = Real.sqrt (P ^ 2 - D) := by dsimp [lam]; ring
    rw [h1, h2, hrad, hPD]; ring
  have hsum_nn : 0 ≤ α + β := by rw [hsum]; positivity
  have hmul_nn : 0 ≤ α * β := by rw [hαβ]; positivity
  have hα_nn : 0 ≤ α := by nlinarith
  have hquad (w₀ w₁ : ℂ) :
      lam * (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2) - (‖w₀ + z₁ * w₁‖ ^ 2 + ‖z₂ * w₀ + w₁‖ ^ 2) =
        α * ‖w₀‖ ^ 2 - 2 * (star w₀ * c * w₁).re + β * ‖w₁‖ ^ 2 := by
    dsimp [α, β, c]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rcases eq_or_lt_of_le hα_nn with hα0 | hαpos
  · refine ⟨1, 0, by simp, ?_⟩
    have hq := hquad 1 0
    have h10 : (‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2) = 1 := by simp
    have h20 : (star (1 : ℂ) * c * 0).re = 0 := by simp
    have h30 : ‖(1 : ℂ) + z₁ * 0‖ ^ 2 + ‖z₂ * 1 + 0‖ ^ 2 = 1 + ‖z₂‖ ^ 2 := by simp
    rw [h10, mul_one, h30, h20] at hq
    simp only [norm_one, one_pow, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_one, mul_zero, sub_zero, add_zero] at hq
    have : lam - (1 + ‖z₂‖ ^ 2) = 0 := by
      have : α = 0 := hα0.symm
      dsimp [α] at this
      linarith
    linarith
  · set r := Real.sqrt (‖c‖ ^ 2 + α ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr2 : r ^ 2 = ‖c‖ ^ 2 + α ^ 2 := Real.sq_sqrt (by positivity)
    have hnorm_r : ‖(r : ℂ)‖ = r := Complex.norm_of_nonneg hr_pos.le
    have hnorm_ar : ‖((α / r : ℝ) : ℂ)‖ = α / r :=
      Complex.norm_of_nonneg (div_nonneg hαpos.le hr_pos.le)
    have hnorm1 : ‖c / (r : ℂ)‖ ^ 2 + ‖((α / r : ℝ) : ℂ)‖ ^ 2 = 1 := by
      rw [norm_div, hnorm_r, hnorm_ar, div_pow, div_pow, ← add_div, hr2, div_self (by positivity)]
    refine ⟨c / (r : ℂ), ((α / r : ℝ) : ℂ), hnorm1, ?_⟩
    have hq := hquad (c / (r : ℂ)) ((α / r : ℝ) : ℂ)
    have h0 : α * ‖c / (r : ℂ)‖ ^ 2 - 2 * (star (c / (r : ℂ)) * c * ((α / r : ℝ) : ℂ)).re +
        β * ‖((α / r : ℝ) : ℂ)‖ ^ 2 = 0 := by
      have hαβ' : α * β = c.re ^ 2 + c.im ^ 2 := by
        simpa [Complex.sq_norm, Complex.normSq_apply, ← sq] using hαβ
      have hc2 : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
        simp [Complex.sq_norm, Complex.normSq_apply, ← sq]
      rw [norm_div, hnorm_r, hnorm_ar, div_pow, hc2]
      simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
        Complex.ofReal_re, Complex.ofReal_im]
      have hr_ne : r ≠ 0 := hr_pos.ne'
      field_simp
      linear_combination α * hαβ'
    rw [hnorm1, mul_one, h0] at hq
    linarith

private def P_fn (a b : ℂ) (t : ℝ) : ℝ :=
  1 + ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a.re * b.re + a.im * b.im) * t

private def Q_fn (a b : ℂ) (t : ℝ) : ℝ :=
  let Δ := b.re * a.im - a.re * b.im;
  -(4 * Δ ^ 2) * t ^ 2 + (8 * a.re * b.re) * t + 4 * (a.re ^ 2 + b.re ^ 2 + Δ ^ 2)

private def val2_fn (a b : ℂ) : ℝ :=
  let x₁ := a.re
  let y₁ := a.im
  let x₂ := b.re
  let y₂ := b.im
  let p₀ := 1 + ‖a‖ ^ 2 + ‖b‖ ^ 2
  let p₁ := 2 * (x₁ * x₂ + y₁ * y₂)
  let Δ := x₂ * y₁ - x₁ * y₂
  let A := 4 * Δ ^ 2
  let B := 8 * x₁ * x₂
  let C := 4 * (x₁ ^ 2 + x₂ ^ 2 + Δ ^ 2)
  let ep := max (max ‖1 + a + b‖ ‖1 - a - b‖) (max ‖1 + a - b‖ ‖1 - a + b‖)
  let t_star := B / (2 * A) + p₁ * Real.sqrt (B ^ 2 + 4 * A * C) / (4 * A * ‖a * b‖)
  if 0 < A ∧ -1 ≤ t_star ∧ t_star ≤ 1 then
    max (ep ^ 2) (p₀ + p₁ * B / (2 * A) + (‖a * b‖ / A) * Real.sqrt (B ^ 2 + 4 * A * C))
  else
    ep ^ 2

private lemma normFormula_eq (a b : ℂ) : normFormula a b = Real.sqrt (val2_fn a b) := rfl

private lemma theta_eval (a b : ℂ) (θ : ℝ) :
    let z₁ := a + b * Complex.exp (-Complex.I * θ)
    let z₂ := a + b * Complex.exp (Complex.I * θ)
    1 + (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) / 2 = P_fn a b (Real.cos θ) ∧
    (1 + (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) / 2) ^ 2 - ‖1 - z₁ * z₂‖ ^ 2 = Q_fn a b (Real.cos θ) := by
  intro z₁ z₂
  have hexp1 : Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp2 : Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have hneg : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hP : 1 + (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) / 2 = P_fn a b (Real.cos θ) := by
    dsimp [z₁, z₂, P_fn]
    rw [hexp1, hexp2]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination (b.re ^ 2 + b.im ^ 2) * (Real.sin_sq_add_cos_sq θ)
  refine ⟨hP, ?_⟩
  rw [hP]
  have hprod : z₁ * z₂ = a ^ 2 + b ^ 2 + 2 * a * b * (Real.cos θ : ℂ) := by
    dsimp [z₁, z₂]
    rw [hexp1, hexp2]
    have h1 : ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) *
        ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) = 1 := by
      have hsc : ((Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2) = 1 := by
        exact_mod_cast Real.sin_sq_add_cos_sq θ
      calc ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) *
            ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)
          = (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
        _ = 1 := hsc
    calc (a + b * (↑(Real.cos θ) - ↑(Real.sin θ) * Complex.I)) *
          (a + b * (↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I))
        = a ^ 2 + 2 * a * b * ↑(Real.cos θ) +
            b ^ 2 * ((↑(Real.cos θ) - ↑(Real.sin θ) * Complex.I) *
              (↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I)) := by ring
      _ = a ^ 2 + b ^ 2 + 2 * a * b * ↑(Real.cos θ) := by rw [h1]; ring
  change P_fn a b (Real.cos θ) ^ 2 - ‖1 - z₁ * z₂‖ ^ 2 = Q_fn a b (Real.cos θ)
  rw [hprod]
  dsimp [P_fn, Q_fn]
  rw [sq a, sq b, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring

private lemma ep_sq_eq (a b : ℂ) :
    let ep := max (max ‖1 + a + b‖ ‖1 - a - b‖) (max ‖1 + a - b‖ ‖1 - a + b‖)
    0 ≤ Q_fn a b 1 ∧ 0 ≤ Q_fn a b (-1) ∧
    ep ^ 2 = max (P_fn a b 1 + Real.sqrt (Q_fn a b 1))
                 (P_fn a b (-1) + Real.sqrt (Q_fn a b (-1))) := by
  intro ep
  have hQ1 : Q_fn a b 1 = (2 * (a.re + b.re)) ^ 2 := by dsimp [Q_fn]; ring
  have hQm1 : Q_fn a b (-1) = (2 * (a.re - b.re)) ^ 2 := by dsimp [Q_fn]; ring
  refine ⟨by rw [hQ1]; positivity, by rw [hQm1]; positivity, ?_⟩
  rw [hQ1, hQm1, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  have h1 : P_fn a b 1 + |2 * (a.re + b.re)| = max (‖1 + a + b‖ ^ 2) (‖1 - a - b‖ ^ 2) := by
    dsimp [P_fn]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    rcases le_or_gt 0 (a.re + b.re) with h | h
    · rw [abs_of_nonneg (by linarith only [h])]
      have hle : (1 - a.re - b.re) * (1 - a.re - b.re) + (0 - a.im - b.im) * (0 - a.im - b.im) ≤
          (1 + a.re + b.re) * (1 + a.re + b.re) + (0 + a.im + b.im) * (0 + a.im + b.im) := by
        nlinarith only [h]
      rw [eq_comm, max_eq_left hle]; ring
    · rw [abs_of_neg (by linarith only [h])]
      have hle : (1 + a.re + b.re) * (1 + a.re + b.re) + (0 + a.im + b.im) * (0 + a.im + b.im) ≤
          (1 - a.re - b.re) * (1 - a.re - b.re) + (0 - a.im - b.im) * (0 - a.im - b.im) := by
        nlinarith only [h]
      rw [eq_comm, max_eq_right hle]; ring
  have h2 : P_fn a b (-1) + |2 * (a.re - b.re)| = max (‖1 + a - b‖ ^ 2) (‖1 - a + b‖ ^ 2) := by
    dsimp [P_fn]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    rcases le_or_gt 0 (a.re - b.re) with h | h
    · rw [abs_of_nonneg (by linarith only [h])]
      have hle : (1 - a.re + b.re) * (1 - a.re + b.re) + (0 - a.im + b.im) * (0 - a.im + b.im) ≤
          (1 + a.re - b.re) * (1 + a.re - b.re) + (0 + a.im - b.im) * (0 + a.im - b.im) := by
        nlinarith only [h]
      rw [eq_comm, max_eq_left hle]; ring
    · rw [abs_of_neg (by linarith only [h])]
      have hle : (1 + a.re - b.re) * (1 + a.re - b.re) + (0 + a.im - b.im) * (0 + a.im - b.im) ≤
          (1 - a.re + b.re) * (1 - a.re + b.re) + (0 - a.im + b.im) * (0 - a.im + b.im) := by
        nlinarith only [h]
      rw [eq_comm, max_eq_right hle]; ring
  rw [h1, h2]
  have hsq_max : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (max x y) ^ 2 = max (x ^ 2) (y ^ 2) := by
    intro x y hx hy
    rcases le_total x y with hxy | hxy
    · rw [max_eq_right hxy, max_eq_right (sq_le_sq' (by linarith) hxy)]
    · rw [max_eq_left hxy, max_eq_left (sq_le_sq' (by linarith) hxy)]
  dsimp [ep]
  rw [hsq_max _ _ (by positivity) (by positivity),
      hsq_max _ _ (norm_nonneg _) (norm_nonneg _),
      hsq_max _ _ (norm_nonneg _) (norm_nonneg _)]

private lemma Q_fn_nonneg_of_mem_Icc (a b : ℂ) {t : ℝ} (ht : -1 ≤ t ∧ t ≤ 1) : 0 ≤ Q_fn a b t := by
  obtain ⟨h1, hm1, _⟩ := ep_sq_eq a b
  have hid : Q_fn a b t = ((1 + t) / 2) * Q_fn a b 1 + ((1 - t) / 2) * Q_fn a b (-1) +
      (4 * (b.re * a.im - a.re * b.im) ^ 2) * (1 - t ^ 2) := by
    dsimp [Q_fn]; ring
  rw [hid]
  have h1t : 0 ≤ (1 + t) / 2 := by linarith only [ht.1]
  have h2t : 0 ≤ (1 - t) / 2 := by linarith only [ht.2]
  have h3t : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht.1, ht.2]
  positivity

private lemma quad_cs (p₁ A R u : ℝ) (hA : 0 ≤ A) (hRu : 0 ≤ R ^ 2 - u ^ 2) (hR : 0 ≤ R) :
    p₁ * u + Real.sqrt (A * (R ^ 2 - u ^ 2)) ≤ Real.sqrt (p₁ ^ 2 + A) * R := by
  have hsq : (p₁ * u + Real.sqrt (A * (R ^ 2 - u ^ 2))) ^ 2 ≤
      (Real.sqrt (p₁ ^ 2 + A) * R) ^ 2 := by
    have hq : Real.sqrt (A * (R ^ 2 - u ^ 2)) = Real.sqrt A * Real.sqrt (R ^ 2 - u ^ 2) :=
      Real.sqrt_mul hA _
    rw [hq, mul_pow, Real.sq_sqrt (by positivity)]
    have hr1 : Real.sqrt (R ^ 2 - u ^ 2) ^ 2 = R ^ 2 - u ^ 2 := Real.sq_sqrt hRu
    have hr2 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
    have hdiff : 0 ≤ (p₁ * Real.sqrt (R ^ 2 - u ^ 2) - Real.sqrt A * u) ^ 2 := sq_nonneg _
    nlinarith only [hdiff, hr1, hr2]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hR)

private lemma quad_key (p₁ A R K v : ℝ) (hA : 0 < A) (hK : 0 < K) (hR : 0 ≤ R)
    (hpK : p₁ ^ 2 + A = K ^ 2) (hQv : 0 ≤ A * (R ^ 2 - v ^ 2)) :
    (v ≤ p₁ * R / K → A * v ≤ p₁ * Real.sqrt (A * (R ^ 2 - v ^ 2))) ∧
    (p₁ * R / K ≤ v → p₁ * Real.sqrt (A * (R ^ 2 - v ^ 2)) ≤ A * v) := by
  set u_star := p₁ * R / K
  have hu2 : u_star ^ 2 = (p₁ ^ 2 / K ^ 2) * R ^ 2 := by dsimp [u_star]; ring
  have hdiff : p₁ ^ 2 * (A * (R ^ 2 - v ^ 2)) - (A * v) ^ 2 =
      A * K ^ 2 * (u_star ^ 2 - v ^ 2) := by
    rw [hu2, ← hpK]
    field_simp [hK.ne']; ring
  have hAK_nn : 0 ≤ A * K ^ 2 := by positivity
  constructor
  · intro hvu
    rcases le_or_gt 0 p₁ with hp | hp
    · have hu_nn : 0 ≤ u_star := div_nonneg (mul_nonneg hp hR) hK.le
      rcases le_or_gt v 0 with hv0 | hv0
      · exact (mul_nonpos_of_nonneg_of_nonpos hA.le hv0).trans
          (mul_nonneg hp (Real.sqrt_nonneg _))
      · have hsq : (A * v) ^ 2 ≤ (p₁ * Real.sqrt (A * (R ^ 2 - v ^ 2))) ^ 2 := by
          simp only [mul_pow, Real.sq_sqrt hQv]
          have : 0 ≤ A * K ^ 2 * (u_star ^ 2 - v ^ 2) :=
            mul_nonneg hAK_nn (by nlinarith only [hvu, hv0, hu_nn])
          linarith only [hdiff, this]
        exact le_of_sq_le_sq hsq (mul_nonneg hp (Real.sqrt_nonneg _))
    · have hu_np : u_star ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hp.le hR) hK.le
      have hv0 : v ≤ 0 := hvu.trans hu_np
      have hsq : (p₁ * Real.sqrt (A * (R ^ 2 - v ^ 2))) ^ 2 ≤ (A * v) ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt hQv]
        have : A * K ^ 2 * (u_star ^ 2 - v ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hAK_nn (by nlinarith only [hvu, hv0, hu_np])
        linarith only [hdiff, this]
      have hneg : -p₁ * Real.sqrt (A * (R ^ 2 - v ^ 2)) ≤ -(A * v) :=
        le_of_sq_le_sq (by linarith only [hsq]) (by linarith only [mul_nonpos_of_nonneg_of_nonpos hA.le hv0])
      linarith only [hneg]
  · intro huv
    rcases le_or_gt 0 p₁ with hp | hp
    · have hu_nn : 0 ≤ u_star := div_nonneg (mul_nonneg hp hR) hK.le
      have hv0 : 0 ≤ v := hu_nn.trans huv
      have hsq : (p₁ * Real.sqrt (A * (R ^ 2 - v ^ 2))) ^ 2 ≤ (A * v) ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt hQv]
        have : A * K ^ 2 * (u_star ^ 2 - v ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hAK_nn (by nlinarith only [huv, hv0, hu_nn])
        linarith only [hdiff, this]
      exact le_of_sq_le_sq hsq (mul_nonneg hA.le hv0)
    · have hu_np : u_star ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hp.le hR) hK.le
      rcases le_or_gt 0 v with hv0 | hv0
      · exact (mul_nonpos_of_nonpos_of_nonneg hp.le (Real.sqrt_nonneg _)).trans
          (mul_nonneg hA.le hv0)
      · have hsq : (A * v) ^ 2 ≤ (p₁ * Real.sqrt (A * (R ^ 2 - v ^ 2))) ^ 2 := by
          simp only [mul_pow, Real.sq_sqrt hQv]
          have : 0 ≤ A * K ^ 2 * (u_star ^ 2 - v ^ 2) :=
            mul_nonneg hAK_nn (by nlinarith only [huv, hv0, hu_np])
          linarith only [hdiff, this]
        have hneg : -(A * v) ≤ -p₁ * Real.sqrt (A * (R ^ 2 - v ^ 2)) :=
          le_of_sq_le_sq (by linarith only [hsq]) (mul_nonneg (by linarith only [hp]) (Real.sqrt_nonneg _))
        linarith only [hneg]

private lemma quad_mono_left (p₁ A R K v₁ v₂ : ℝ) (hA : 0 < A) (hK : 0 < K) (hR : 0 < R)
    (hpK : p₁ ^ 2 + A = K ^ 2)
    (hQv1 : 0 ≤ A * (R ^ 2 - v₁ ^ 2)) (hQv2 : 0 ≤ A * (R ^ 2 - v₂ ^ 2))
    (h1 : p₁ * R / K < v₁) (h12 : v₁ ≤ v₂) :
    p₁ * v₂ + Real.sqrt (A * (R ^ 2 - v₂ ^ 2)) ≤
      p₁ * v₁ + Real.sqrt (A * (R ^ 2 - v₁ ^ 2)) := by
  set u_star := p₁ * R / K
  have hk1 := (quad_key p₁ A R K v₁ hA hK hR.le hpK hQv1).2 h1.le
  have hk2 := (quad_key p₁ A R K v₂ hA hK hR.le hpK hQv2).2 (h1.le.trans h12)
  set s1 := Real.sqrt (A * (R ^ 2 - v₁ ^ 2))
  set s2 := Real.sqrt (A * (R ^ 2 - v₂ ^ 2))
  have hsum : p₁ * (s1 + s2) ≤ A * (v₁ + v₂) := by linarith only [hk1, hk2]
  have hs12_nn : 0 ≤ s1 + s2 := by positivity
  rcases eq_or_lt_of_le hs12_nn with h0 | hpos
  · have hs1 : s1 = 0 := by linarith only [h0, show 0 ≤ s1 by positivity, show 0 ≤ s2 by positivity]
    have hs2 : s2 = 0 := by linarith only [h0, show 0 ≤ s1 by positivity, show 0 ≤ s2 by positivity]
    have hv12 : v₂ ^ 2 = v₁ ^ 2 := by
      have : s1 ^ 2 - s2 ^ 2 = A * (v₂ ^ 2 - v₁ ^ 2) := by
        rw [Real.sq_sqrt hQv1, Real.sq_sqrt hQv2]; ring
      rw [hs1, hs2] at this
      have : v₂ ^ 2 - v₁ ^ 2 = 0 := (mul_eq_zero.mp (by linarith only [this])).resolve_left hA.ne'
      linarith only [this]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv12 with heq | heq
    · rw [heq, hs1, hs2]
    · have hv1_sq : v₁ ^ 2 = R ^ 2 := by
        have : s1 ^ 2 = A * (R ^ 2 - v₁ ^ 2) := Real.sq_sqrt hQv1
        rw [hs1] at this
        have : R ^ 2 - v₁ ^ 2 = 0 := (mul_eq_zero.mp (by linarith only [this])).resolve_left hA.ne'
        linarith only [this]
      have hu_lt : -R < u_star ∧ u_star < R := by
        have hsq : u_star ^ 2 < R ^ 2 := by
          rw [show u_star ^ 2 = (p₁ ^ 2 / K ^ 2) * R ^ 2 by dsimp [u_star]; ring]
          have h1' : p₁ ^ 2 / K ^ 2 < 1 := by
            rw [div_lt_one (sq_pos_iff.mpr hK.ne'), ← hpK]; linarith only [hA]
          have hR2 : 0 < R ^ 2 := sq_pos_iff.mpr hR.ne'
          nlinarith only [h1', hR2]
        exact abs_lt_of_sq_lt_sq' hsq hR.le
      have hv1_pos : 0 < v₁ := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv1_sq with rfl | rfl <;> linarith only [h1, hR, hu_lt.1]
      linarith only [h12, hv1_pos, heq]
  · have hmul : (p₁ * (v₂ - v₁)) * (s1 + s2) ≤ (s1 - s2) * (s1 + s2) := by
      have h1' : (s1 - s2) * (s1 + s2) = A * (v₂ ^ 2 - v₁ ^ 2) := by
        calc (s1 - s2) * (s1 + s2) = s1 ^ 2 - s2 ^ 2 := by ring
          _ = A * (R ^ 2 - v₁ ^ 2) - A * (R ^ 2 - v₂ ^ 2) := by rw [Real.sq_sqrt hQv1, Real.sq_sqrt hQv2]
          _ = A * (v₂ ^ 2 - v₁ ^ 2) := by ring
      rw [h1']
      calc (p₁ * (v₂ - v₁)) * (s1 + s2)
          = (v₂ - v₁) * (p₁ * (s1 + s2)) := by ring
        _ ≤ (v₂ - v₁) * (A * (v₁ + v₂)) := mul_le_mul_of_nonneg_left hsum (by linarith only [h12])
        _ = A * (v₂ ^ 2 - v₁ ^ 2) := by ring
    have hfin : p₁ * (v₂ - v₁) ≤ s1 - s2 := le_of_mul_le_mul_right hmul hpos
    linarith only [hfin]

private lemma quad_mono_right (p₁ A R K v₁ v₂ : ℝ) (hA : 0 < A) (hK : 0 < K) (hR : 0 < R)
    (hpK : p₁ ^ 2 + A = K ^ 2)
    (hQv1 : 0 ≤ A * (R ^ 2 - v₁ ^ 2)) (hQv2 : 0 ≤ A * (R ^ 2 - v₂ ^ 2))
    (h12 : v₁ ≤ v₂) (h2 : v₂ < p₁ * R / K) :
    p₁ * v₁ + Real.sqrt (A * (R ^ 2 - v₁ ^ 2)) ≤
      p₁ * v₂ + Real.sqrt (A * (R ^ 2 - v₂ ^ 2)) := by
  set u_star := p₁ * R / K
  have hk1 := (quad_key p₁ A R K v₁ hA hK hR.le hpK hQv1).1 (h12.trans h2.le)
  have hk2 := (quad_key p₁ A R K v₂ hA hK hR.le hpK hQv2).1 h2.le
  set s1 := Real.sqrt (A * (R ^ 2 - v₁ ^ 2))
  set s2 := Real.sqrt (A * (R ^ 2 - v₂ ^ 2))
  have hsum : A * (v₁ + v₂) ≤ p₁ * (s1 + s2) := by linarith only [hk1, hk2]
  have hs12_nn : 0 ≤ s1 + s2 := by positivity
  rcases eq_or_lt_of_le hs12_nn with h0 | hpos
  · have hs1 : s1 = 0 := by linarith only [h0, show 0 ≤ s1 by positivity, show 0 ≤ s2 by positivity]
    have hs2 : s2 = 0 := by linarith only [h0, show 0 ≤ s1 by positivity, show 0 ≤ s2 by positivity]
    have hv12 : v₂ ^ 2 = v₁ ^ 2 := by
      have : s1 ^ 2 - s2 ^ 2 = A * (v₂ ^ 2 - v₁ ^ 2) := by
        rw [Real.sq_sqrt hQv1, Real.sq_sqrt hQv2]; ring
      rw [hs1, hs2] at this
      have : v₂ ^ 2 - v₁ ^ 2 = 0 := (mul_eq_zero.mp (by linarith only [this])).resolve_left hA.ne'
      linarith only [this]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv12 with heq | heq
    · rw [heq, hs1, hs2]
    · have hv2_sq : v₂ ^ 2 = R ^ 2 := by
        have : s2 ^ 2 = A * (R ^ 2 - v₂ ^ 2) := Real.sq_sqrt hQv2
        rw [hs2] at this
        have : R ^ 2 - v₂ ^ 2 = 0 := (mul_eq_zero.mp (by linarith only [this])).resolve_left hA.ne'
        linarith only [this]
      have hu_lt : -R < u_star ∧ u_star < R := by
        have hsq : u_star ^ 2 < R ^ 2 := by
          rw [show u_star ^ 2 = (p₁ ^ 2 / K ^ 2) * R ^ 2 by dsimp [u_star]; ring]
          have h1' : p₁ ^ 2 / K ^ 2 < 1 := by
            rw [div_lt_one (sq_pos_iff.mpr hK.ne'), ← hpK]; linarith only [hA]
          have hR2 : 0 < R ^ 2 := sq_pos_iff.mpr hR.ne'
          nlinarith only [h1', hR2]
        exact abs_lt_of_sq_lt_sq' hsq hR.le
      have hv2_neg : v₂ < 0 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv2_sq with rfl | rfl <;> linarith only [h2, hR, hu_lt.2]
      linarith only [h12, hv2_neg, heq]
  · have hmul : (s1 - s2) * (s1 + s2) ≤ (p₁ * (v₂ - v₁)) * (s1 + s2) := by
      have h1' : (s1 - s2) * (s1 + s2) = A * (v₂ ^ 2 - v₁ ^ 2) := by
        calc (s1 - s2) * (s1 + s2) = s1 ^ 2 - s2 ^ 2 := by ring
          _ = A * (R ^ 2 - v₁ ^ 2) - A * (R ^ 2 - v₂ ^ 2) := by rw [Real.sq_sqrt hQv1, Real.sq_sqrt hQv2]
          _ = A * (v₂ ^ 2 - v₁ ^ 2) := by ring
      rw [h1']
      calc A * (v₂ ^ 2 - v₁ ^ 2)
          = (v₂ - v₁) * (A * (v₁ + v₂)) := by ring
        _ ≤ (v₂ - v₁) * (p₁ * (s1 + s2)) := mul_le_mul_of_nonneg_left hsum (by linarith only [h12])
        _ = (p₁ * (v₂ - v₁)) * (s1 + s2) := by ring
    have hfin : s1 - s2 ≤ p₁ * (v₂ - v₁) := le_of_mul_le_mul_right hmul hpos
    linarith only [hfin]

private lemma quad_star_eval (p₀ p₁ A B R K : ℝ) (hA : 0 < A) (hK : 0 < K)
    (hpK : p₁ ^ 2 + A = K ^ 2) (hR : 0 ≤ R) :
    (p₀ + p₁ * B / (2 * A) + p₁ * (p₁ * R / K)) +
        Real.sqrt (A * (R ^ 2 - (p₁ * R / K) ^ 2)) =
      p₀ + p₁ * B / (2 * A) + K * R := by
  have hK_ne : K ≠ 0 := hK.ne'
  have hQ : A * (R ^ 2 - (p₁ * R / K) ^ 2) = (A * R / K) ^ 2 := by
    field_simp [hK_ne]
    rw [← hpK]
    ring
  rw [hQ, Real.sqrt_sq (by positivity)]
  field_simp [hK_ne]
  calc (p₀ * 2 * A + p₁ * B) * K + p₁ ^ 2 * 2 * A * R + 2 * A ^ 2 * R
      = (p₀ * 2 * A + p₁ * B) * K + 2 * A * R * (p₁ ^ 2 + A) := by ring
    _ = (p₀ * 2 * A + p₁ * B) * K + 2 * A * R * K ^ 2 := by rw [hpK]
    _ = K * (p₀ * 2 * A + p₁ * B + 2 * A * R * K) := by ring

private lemma opt_bound_and_attained (a b : ℂ) :
    (∀ t : ℝ, -1 ≤ t → t ≤ 1 → P_fn a b t + Real.sqrt (Q_fn a b t) ≤ val2_fn a b) ∧
    (∃ t : ℝ, -1 ≤ t ∧ t ≤ 1 ∧ P_fn a b t + Real.sqrt (Q_fn a b t) = val2_fn a b) := by
  set x₁ := a.re
  set y₁ := a.im
  set x₂ := b.re
  set y₂ := b.im
  set p₀ := 1 + ‖a‖ ^ 2 + ‖b‖ ^ 2
  set p₁ := 2 * (x₁ * x₂ + y₁ * y₂)
  set Δ := x₂ * y₁ - x₁ * y₂
  set A := 4 * Δ ^ 2
  set B := 8 * x₁ * x₂
  set C := 4 * (x₁ ^ 2 + x₂ ^ 2 + Δ ^ 2)
  set ep := max (max ‖1 + a + b‖ ‖1 - a - b‖) (max ‖1 + a - b‖ ‖1 - a + b‖)
  obtain ⟨hQ1, hQm1, hep⟩ := ep_sq_eq a b
  by_cases hA : 0 < A
  · have hΔ : Δ ≠ 0 := by intro h0; simp [A, h0] at hA
    have hab_pos : 0 < ‖a * b‖ := by
      rw [norm_pos_iff, mul_ne_zero_iff]
      refine ⟨fun ha => hΔ (by dsimp [Δ, x₁, y₁]; simp [ha]),
        fun hb => hΔ (by dsimp [Δ, x₂, y₂]; simp [hb])⟩
    have hD_pos : 0 < B ^ 2 + 4 * A * C := by
      have : B ^ 2 + 4 * A * C = 64 * (x₁ ^ 2 * x₂ ^ 2 + Δ ^ 2 * (x₁ ^ 2 + x₂ ^ 2 + Δ ^ 2)) := by
        dsimp [A, B, C]; ring
      rw [this]
      have h1 : 0 < Δ ^ 4 := by positivity
      have h2 : 0 ≤ x₁ ^ 2 * x₂ ^ 2 + Δ ^ 2 * (x₁ ^ 2 + x₂ ^ 2) := by positivity
      linarith only [h1, h2]
    set D := Real.sqrt (B ^ 2 + 4 * A * C)
    set R := D / (2 * A)
    set K := 2 * ‖a * b‖
    have hK_pos : 0 < K := by positivity
    have hR_pos : 0 < R := div_pos (Real.sqrt_pos.mpr hD_pos) (by positivity)
    have hD2 : D ^ 2 = B ^ 2 + 4 * A * C := Real.sq_sqrt hD_pos.le
    have hpK : p₁ ^ 2 + A = K ^ 2 := by
      have hsq_ab : ‖a * b‖ ^ 2 = (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) := by
        rw [norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply]
        dsimp [x₁, y₁, x₂, y₂]; ring
      rw [show K ^ 2 = 4 * ‖a * b‖ ^ 2 by dsimp [K]; ring, hsq_ab]
      dsimp [p₁, A, Δ]; ring
    have hQ_eq : ∀ s : ℝ, Q_fn a b s = A * (R ^ 2 - (s - B / (2 * A)) ^ 2) := by
      intro s
      dsimp [Q_fn, R]
      have hA_ne : A ≠ 0 := hA.ne'
      field_simp [hA_ne]
      rw [hD2]
      dsimp [A, B, C, Δ, x₁, y₁, x₂, y₂]; ring
    have hP_eq : ∀ s : ℝ, P_fn a b s = p₀ + p₁ * B / (2 * A) + p₁ * (s - B / (2 * A)) := by
      intro s; dsimp [P_fn, p₀, p₁, x₁, y₁, x₂, y₂]; ring
    have hKR : K * R = (‖a * b‖ / A) * D := by
      dsimp [K, R]
      have hA_ne : A ≠ 0 := hA.ne'
      field_simp [hA_ne]
    set t_star := B / (2 * A) + p₁ * D / (4 * A * ‖a * b‖)
    have hu_star : t_star - B / (2 * A) = p₁ * R / K := by
      dsimp [t_star, R, K]
      have hA_ne : A ≠ 0 := hA.ne'
      have hab_ne : ‖a * b‖ ≠ 0 := hab_pos.ne'
      field_simp [hA_ne, hab_ne]; ring
    have hglobal : ∀ s : ℝ, 0 ≤ Q_fn a b s →
        P_fn a b s + Real.sqrt (Q_fn a b s) ≤ p₀ + p₁ * B / (2 * A) + (‖a * b‖ / A) * D := by
      intro s hQs
      have hRu : 0 ≤ R ^ 2 - (s - B / (2 * A)) ^ 2 := by
        rw [hQ_eq s] at hQs
        exact nonneg_of_mul_nonneg_right hQs hA
      have hcs := quad_cs p₁ A R (s - B / (2 * A)) hA.le hRu hR_pos.le
      have hK_sqrt : Real.sqrt (p₁ ^ 2 + A) = K := by
        rw [hpK, Real.sqrt_sq hK_pos.le]
      rw [← hQ_eq s, hK_sqrt, hKR] at hcs
      rw [hP_eq s]
      linarith only [hcs]
    have hval2_eq : val2_fn a b =
        if 0 < A ∧ -1 ≤ t_star ∧ t_star ≤ 1 then
          max (ep ^ 2) (p₀ + p₁ * B / (2 * A) + (‖a * b‖ / A) * D)
        else ep ^ 2 := rfl
    rw [hval2_eq]
    split_ifs with hcond
    · have hep_le : ep ^ 2 ≤ p₀ + p₁ * B / (2 * A) + (‖a * b‖ / A) * D := by
        rw [hep]
        exact max_le (hglobal 1 hQ1) (hglobal (-1) hQm1)
      rw [max_eq_right hep_le]
      refine ⟨fun t ht1 ht2 => hglobal t (Q_fn_nonneg_of_mem_Icc a b ⟨ht1, ht2⟩),
        ⟨t_star, hcond.2.1, hcond.2.2, ?_⟩⟩
      rw [hP_eq t_star, hQ_eq t_star, hu_star, ← hKR]
      exact quad_star_eval p₀ p₁ A B R K hA hK_pos hpK hR_pos.le
    · have hnot : t_star < -1 ∨ 1 < t_star := by
        by_contra h; push Not at h; exact hcond ⟨hA, h.1, h.2⟩
      refine ⟨fun t ht1 ht2 => ?_, ?_⟩
      · have hQt := Q_fn_nonneg_of_mem_Icc a b ⟨ht1, ht2⟩
        rcases hnot with hlt | hgt
        · have hmono := quad_mono_left p₁ A R K (-1 - B / (2 * A)) (t - B / (2 * A))
            hA hK_pos hR_pos hpK (by rw [← hQ_eq (-1)]; exact hQm1) (by rw [← hQ_eq t]; exact hQt)
            (by rw [← hu_star]; linarith only [hlt]) (by linarith only [ht1])
          rw [← hQ_eq (-1), ← hQ_eq t] at hmono
          have hp1 := hP_eq t
          have hp2 := hP_eq (-1)
          rw [hep]
          exact (by linarith only [hmono, hp1, hp2] : P_fn a b t + Real.sqrt (Q_fn a b t) ≤
            P_fn a b (-1) + Real.sqrt (Q_fn a b (-1))).trans (le_max_right _ _)
        · have hmono := quad_mono_right p₁ A R K (t - B / (2 * A)) (1 - B / (2 * A))
            hA hK_pos hR_pos hpK (by rw [← hQ_eq t]; exact hQt) (by rw [← hQ_eq 1]; exact hQ1)
            (by linarith only [ht2]) (by rw [← hu_star]; linarith only [hgt])
          rw [← hQ_eq 1, ← hQ_eq t] at hmono
          have hp1 := hP_eq t
          have hp2 := hP_eq 1
          rw [hep]
          exact (by linarith only [hmono, hp1, hp2] : P_fn a b t + Real.sqrt (Q_fn a b t) ≤
            P_fn a b 1 + Real.sqrt (Q_fn a b 1)).trans (le_max_left _ _)
      · rw [hep]
        rcases le_total (P_fn a b 1 + Real.sqrt (Q_fn a b 1))
            (P_fn a b (-1) + Real.sqrt (Q_fn a b (-1))) with hle | hle
        · exact ⟨-1, by norm_num, by norm_num, (max_eq_right hle).symm⟩
        · exact ⟨1, by norm_num, by norm_num, (max_eq_left hle).symm⟩
  · have hA0 : A = 0 := le_antisymm (not_lt.mp hA) (by dsimp [A]; positivity)
    have hΔ0 : Δ = 0 := sq_eq_zero_iff.mp (by dsimp [A] at hA0; linarith only [hA0])
    have hval2 : val2_fn a b = ep ^ 2 := by
      dsimp [val2_fn]; rw [if_neg (by intro h; exact hA h.1)]
    rw [hval2, hep]
    refine ⟨fun t ht1 ht2 => ?_, ?_⟩
    · by_cases ha0 : a = 0
      · have h1 : P_fn a b t = P_fn a b 1 := by dsimp [P_fn]; simp [ha0]
        have h2 : Q_fn a b t = Q_fn a b 1 := by dsimp [Q_fn]; simp [ha0]
        rw [h1, h2]; exact le_max_left _ _
      · set r := if x₁ ≠ 0 then x₂ / x₁ else y₂ / y₁
        have hbx : x₂ = r * x₁ := by
          by_cases hx1 : x₁ ≠ 0
          · simp [r, hx1, div_mul_cancel₀ _ hx1]
          · have hx1' : x₁ = 0 := not_ne_iff.mp hx1
            have hy1 : y₁ ≠ 0 := fun hy1' => ha0 (Complex.ext hx1' hy1')
            have h0 : x₂ * y₁ = 0 := by
              have := hΔ0; dsimp [Δ] at this; rw [hx1', zero_mul, sub_zero] at this; exact this
            have hx2 : x₂ = 0 := (mul_eq_zero.mp h0).resolve_right hy1
            simp [hx1', hx2]
        have hby : y₂ = r * y₁ := by
          by_cases hx1 : x₁ ≠ 0
          · have hr : r = x₂ / x₁ := if_pos hx1
            have hxy : x₂ * y₁ = x₁ * y₂ := by dsimp [Δ] at hΔ0; linarith only [hΔ0]
            rw [hr]; field_simp [hx1]; linarith only [hxy]
          · have hx1' : x₁ = 0 := not_ne_iff.mp hx1
            have hy1 : y₁ ≠ 0 := fun hy1' => ha0 (Complex.ext hx1' hy1')
            simp [r, hx1, div_mul_cancel₀ _ hy1]
        have hP_eq : ∀ s : ℝ, P_fn a b s = 1 + ‖a‖ ^ 2 * (1 + r ^ 2 + 2 * r * s) := by
          intro s
          dsimp [P_fn]
          rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
          change 1 + (x₁ * x₁ + y₁ * y₁) + (x₂ * x₂ + y₂ * y₂) + 2 * (x₁ * x₂ + y₁ * y₂) * s =
            1 + (x₁ * x₁ + y₁ * y₁) * (1 + r ^ 2 + 2 * r * s)
          rw [hbx, hby]; ring
        have hQ_eq : ∀ s : ℝ, Q_fn a b s = 4 * x₁ ^ 2 * (1 + r ^ 2 + 2 * r * s) := by
          intro s
          dsimp [Q_fn]
          change -(4 * Δ ^ 2) * s ^ 2 + 8 * x₁ * x₂ * s + 4 * (x₁ ^ 2 + x₂ ^ 2 + Δ ^ 2) =
            4 * x₁ ^ 2 * (1 + r ^ 2 + 2 * r * s)
          rw [hΔ0, hbx]; ring
        rcases le_total 0 r with hr | hr
        · have hs : 1 + r ^ 2 + 2 * r * t ≤ 1 + r ^ 2 + 2 * r * 1 := by nlinarith only [hr, ht2]
          have hP : P_fn a b t ≤ P_fn a b 1 := by rw [hP_eq t, hP_eq 1]; gcongr
          have hQ : Q_fn a b t ≤ Q_fn a b 1 := by rw [hQ_eq t, hQ_eq 1]; gcongr
          exact (add_le_add hP (Real.sqrt_le_sqrt hQ)).trans (le_max_left _ _)
        · have hs : 1 + r ^ 2 + 2 * r * t ≤ 1 + r ^ 2 + 2 * r * (-1) := by nlinarith only [hr, ht1]
          have hP : P_fn a b t ≤ P_fn a b (-1) := by rw [hP_eq t, hP_eq (-1)]; gcongr
          have hQ : Q_fn a b t ≤ Q_fn a b (-1) := by rw [hQ_eq t, hQ_eq (-1)]; gcongr
          exact (add_le_add hP (Real.sqrt_le_sqrt hQ)).trans (le_max_right _ _)
    · rcases le_total (P_fn a b 1 + Real.sqrt (Q_fn a b 1))
          (P_fn a b (-1) + Real.sqrt (Q_fn a b (-1))) with hle | hle
      · exact ⟨-1, by norm_num, by norm_num, (max_eq_right hle).symm⟩
      · exact ⟨1, by norm_num, by norm_num, (max_eq_left hle).symm⟩

private lemma val2_nonneg (a b : ℂ) : 0 ≤ val2_fn a b := by
  obtain ⟨t, ht1, ht2, ht_eq⟩ := (opt_bound_and_attained a b).2
  rw [← ht_eq]
  have hP : 0 ≤ P_fn a b t := by
    have h := (theta_eval a b (Real.arccos t)).1
    rw [Real.cos_arccos ht1 ht2] at h
    rw [← h]
    positivity
  linarith [hP, Real.sqrt_nonneg (Q_fn a b t)]

private lemma fourier_orthog (n : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) =
      if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hn
  · simp [hn]
  · set c : ℂ := Complex.I * (n : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt).const_mul c
      have h2 := h1.cexp.div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h2
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (c * (x : ℂ))) MeasureTheory.volume 0 (2 * Real.pi) :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : Complex.exp (c * (2 * (Real.pi : ℂ))) = 1 := by
      have hmul : c * (2 * (Real.pi : ℂ)) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [c]; ring
      rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
    simp [h2pi]

private lemma parseval_finite (g : ℤ → ℂ) (M : ℕ) :
    let s := Finset.Icc (-(M : ℤ)) M
    let F := fun θ : ℝ => ∑ k ∈ s, g k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F θ‖ ^ 2 = (2 * Real.pi) * ∑ k ∈ s, ‖g k‖ ^ 2 := by
  intro s F
  have hconj_exp : ∀ (m : ℤ) (θ : ℝ),
      star (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
        Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := by
    intro m θ
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  have hpt : ∀ θ : ℝ, ‖F θ‖ ^ 2 =
      ∑ k ∈ s, ∑ m ∈ s,
        (g k * star (g m) * Complex.exp (Complex.I * ((k - m : ℤ) : ℂ) * (θ : ℂ))).re := by
    intro θ
    have hre_norm : ‖F θ‖ ^ 2 = (F θ * star (F θ)).re := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
    rw [hre_norm]
    dsimp [F]
    rw [map_sum, Finset.sum_mul]
    simp only [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, ← Complex.star_def, hconj_exp m θ]
    have hexp : Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
        Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * ((k - m : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hmul : (g k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) *
        (star (g m) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) =
        g k * star (g m) * Complex.exp (Complex.I * ((k - m : ℤ) : ℂ) * (θ : ℂ)) := by
      calc (g k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) *
            (star (g m) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)))
          = g k * star (g m) * (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
              Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) := by ring
        _ = _ := by rw [hexp]
    rw [hmul]
  simp_rw [hpt]
  have hint_term : ∀ k ∈ s, ∀ m ∈ s,
      IntervalIntegrable (fun θ : ℝ =>
        (g k * star (g m) * Complex.exp (Complex.I * ((k - m : ℤ) : ℂ) * (θ : ℂ))).re)
        MeasureTheory.volume 0 (2 * Real.pi) := fun k _ m _ =>
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  rw [intervalIntegral.integral_finsetSum (s := s)
    (f := fun k θ => ∑ m ∈ s,
      (g k * star (g m) * Complex.exp (Complex.I * ((k - m : ℤ) : ℂ) * (θ : ℂ))).re)
    (fun k hk => by simpa only [Finset.sum_fn] using IntervalIntegrable.sum s fun m hm => hint_term k hk m hm)]
  have hterm_sum : ∀ k ∈ s,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑ m ∈ s, (g k * star (g m) * Complex.exp (Complex.I * ((k - m : ℤ) : ℂ) * (θ : ℂ))).re =
      (2 * Real.pi) * ‖g k‖ ^ 2 := by
    intro k hk
    rw [intervalIntegral.integral_finsetSum (fun m hm => hint_term k hk m hm)]
    have hterm : ∀ m ∈ s,
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (g k * star (g m) * Complex.exp (Complex.I * ((k - m : ℤ) : ℂ) * (θ : ℂ))).re =
        if k = m then (2 * Real.pi) * ‖g k‖ ^ 2 else 0 := by
      intro m _
      have hintC : IntervalIntegrable (fun θ : ℝ =>
          g k * star (g m) * Complex.exp (Complex.I * ((k - m : ℤ) : ℂ) * (θ : ℂ)))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable
      have hre : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (g k * star (g m) * Complex.exp (Complex.I * ((k - m : ℤ) : ℂ) * (θ : ℂ))).re =
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            g k * star (g m) * Complex.exp (Complex.I * ((k - m : ℤ) : ℂ) * (θ : ℂ))).re :=
        Complex.reCLM.intervalIntegral_comp_comm hintC
      rw [hre, intervalIntegral.integral_const_mul, fourier_orthog (k - m)]
      by_cases hkm : k = m
      · subst hkm
        rw [sub_self, if_pos rfl, if_pos rfl]
        simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm, Complex.normSq_apply]
        ring
      · rw [if_neg (sub_ne_zero.mpr hkm), if_neg hkm]
        simp
    calc ∑ m ∈ s, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (g k * star (g m) * Complex.exp (Complex.I * ((k - m : ℤ) : ℂ) * (θ : ℂ))).re
        = ∑ m ∈ s, if k = m then (2 * Real.pi) * ‖g k‖ ^ 2 else 0 :=
          Finset.sum_congr rfl fun m hm => hterm m hm
      _ = (2 * Real.pi) * ‖g k‖ ^ 2 := by simp [hk]
  calc ∑ k ∈ s, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑ m ∈ s, (g k * star (g m) * Complex.exp (Complex.I * ((k - m : ℤ) : ℂ) * (θ : ℂ))).re
      = ∑ k ∈ s, (2 * Real.pi) * ‖g k‖ ^ 2 := Finset.sum_congr rfl hterm_sum
    _ = (2 * Real.pi) * ∑ k ∈ s, ‖g k‖ ^ 2 := by rw [Finset.mul_sum]

private def elemIdx (x : Γ) : ℤ :=
  match dihedralSumEquiv x with
  | Sum.inl k => k
  | Sum.inr k => k

private lemma elemIdx_r0 (k : ℤ) : elemIdx (r0 k) = k := by
  simp [elemIdx, dihedralSumEquiv, r0, z0ToInt, intToZ0]

private lemma elemIdx_sr0 (k : ℤ) : elemIdx (sr0 k) = k := by
  simp [elemIdx, dihedralSumEquiv, sr0, z0ToInt, intToZ0]

private def truncLp (N : ℕ) (f : lp (fun _ : Γ => ℂ) 2) : lp (fun _ : Γ => ℂ) 2 :=
  ⟨fun x => if |elemIdx x| ≤ N then f x else 0, by
    change Memℓp (fun x => if |elemIdx x| ≤ N then f x else 0) 2
    exact (lp.memℓp f).mono' fun x => by split_ifs <;> simp⟩

private lemma lp_summable_rpow_two (f : lp (fun _ : Γ => ℂ) 2) :
    Summable (fun x : Γ => ‖f x‖ ^ (2 : ℝ)) := by
  have h : 0 < (2 : ENNReal).toReal := by norm_num
  simpa only [ENNReal.toReal_ofNat] using (memℓp_gen_iff h).mp (lp.memℓp f)

private lemma lp_summable_sq (f : lp (fun _ : Γ => ℂ) 2) :
    Summable (fun x : Γ => ‖f x‖ ^ 2) := by
  simpa only [Real.rpow_two] using lp_summable_rpow_two f

private lemma dihedralSumEquiv_symm_inl (k : ℤ) : dihedralSumEquiv.symm (Sum.inl k) = r0 k := rfl

private lemma dihedralSumEquiv_symm_inr (k : ℤ) : dihedralSumEquiv.symm (Sum.inr k) = sr0 k := rfl

private lemma tsum_gamma_eq (g : Γ → ℝ) (hg : Summable g) :
    ∑' x : Γ, g x = (∑' k : ℤ, g (r0 k)) + ∑' k : ℤ, g (sr0 k) := by
  rw [← dihedralSumEquiv.symm.tsum_eq g]
  have hinl : Summable ((fun y : ℤ ⊕ ℤ => g (dihedralSumEquiv.symm y)) ∘ Sum.inl) :=
    hg.comp_injective (dihedralSumEquiv.symm.injective.comp Sum.inl_injective)
  have hinr : Summable ((fun y : ℤ ⊕ ℤ => g (dihedralSumEquiv.symm y)) ∘ Sum.inr) :=
    hg.comp_injective (dihedralSumEquiv.symm.injective.comp Sum.inr_injective)
  rw [hinl.tsum_sum hinr]
  simp only [dihedralSumEquiv_symm_inl, dihedralSumEquiv_symm_inr]

private lemma lp_norm_sq_eq (f : lp (fun _ : Γ => ℂ) 2) :
    ‖f‖ ^ 2 = (∑' k : ℤ, ‖f (r0 k)‖ ^ 2) + ∑' k : ℤ, ‖f (sr0 k)‖ ^ 2 := by
  have h1 : ‖f‖ ^ (2 : ℝ) = ∑' x : Γ, ‖f x‖ ^ (2 : ℝ) := lp.norm_rpow_eq_tsum (by norm_num) f
  simp only [Real.rpow_two] at h1
  rw [h1]
  exact tsum_gamma_eq (fun x => ‖f x‖ ^ 2) (lp_summable_sq f)

private lemma truncLp_norm_le (N : ℕ) (f : lp (fun _ : Γ => ℂ) 2) : ‖truncLp N f‖ ≤ ‖f‖ := by
  have h1 : ‖truncLp N f‖ ^ (2 : ℝ) = ∑' x : Γ, ‖truncLp N f x‖ ^ (2 : ℝ) :=
    lp.norm_rpow_eq_tsum (by norm_num) (truncLp N f)
  have h2 : ‖f‖ ^ (2 : ℝ) = ∑' x : Γ, ‖f x‖ ^ (2 : ℝ) := lp.norm_rpow_eq_tsum (by norm_num) f
  have hsumm : Summable (fun x : Γ => ‖f x‖ ^ (2 : ℝ)) := lp_summable_rpow_two f
  have hsumm_t : Summable (fun x : Γ => ‖truncLp N f x‖ ^ (2 : ℝ)) := lp_summable_rpow_two (truncLp N f)
  have hle : ‖truncLp N f‖ ^ (2 : ℝ) ≤ ‖f‖ ^ (2 : ℝ) := by
    rw [h1, h2]
    exact hsumm_t.tsum_le_tsum (fun x => by
      dsimp [truncLp]
      split_ifs <;> simp) hsumm
  simp only [Real.rpow_two] at hle
  exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hle

open Classical in
private lemma exists_finset_abs_le (N : ℕ) :
    ∃ SN : Finset Γ, ∀ x : Γ, x ∈ SN ↔ |elemIdx x| ≤ N := by
  let sN := Finset.Icc (-(N : ℤ)) N
  refine ⟨sN.image r0 ∪ sN.image sr0, fun x => ?_⟩
  simp only [Finset.mem_union, Finset.mem_image, sN, Finset.mem_Icc]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · rw [elemIdx_r0, abs_le]; omega
    · rw [elemIdx_sr0, abs_le]; omega
  · intro hx
    rw [abs_le] at hx
    cases hgx : gammaEquiv x with
    | r k =>
      left
      refine ⟨z0ToInt k, ?_, ?_⟩
      · have he : elemIdx x = z0ToInt k := by simp [elemIdx, dihedralSumEquiv, hgx]
        rw [← he]; omega
      · exact gammaEquiv.injective (by simp [r0, intToZ0, z0ToInt, hgx])
    | sr k =>
      right
      refine ⟨z0ToInt k, ?_, ?_⟩
      · have he : elemIdx x = z0ToInt k := by simp [elemIdx, dihedralSumEquiv, hgx]
        rw [← he]; omega
      · exact gammaEquiv.injective (by simp [sr0, intToZ0, z0ToInt, hgx])

open Classical in
private lemma finset_sum_add_tsum_ite_not_mem (g : Γ → ℝ) (hg : Summable g) (S : Finset Γ) :
    (∑ x ∈ S, g x) + ∑' x : Γ, (if x ∈ S then 0 else g x) = ∑' x : Γ, g x := by
  have h1 : ∑' x : Γ, (if x ∈ S then g x else 0) = ∑ x ∈ S, g x := by
    rw [tsum_eq_sum (s := S) (fun x hx => if_neg hx)]
    exact Finset.sum_congr rfl fun x hx => if_pos hx
  have hs1 : Summable (fun x : Γ => if x ∈ S then g x else 0) :=
    summable_of_ne_finset_zero (s := S) fun x hx => if_neg hx
  have hs2 : Summable (fun x : Γ => if x ∈ S then (0 : ℝ) else g x) :=
    (hg.sub hs1).congr fun x => by split_ifs <;> simp
  rw [← h1, ← hs1.tsum_add hs2]
  exact tsum_congr fun x => by split_ifs <;> ring

open Classical in
private lemma exists_truncLp_sub_lt (f : lp (fun _ : Γ => ℂ) 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ‖f - truncLp N f‖ < ε := by
  have hsumm : Summable (fun x : Γ => ‖f x‖ ^ 2) := lp_summable_sq f
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp hsumm.hasSum (ε ^ 2) (sq_pos_of_pos hε)
  set N := S.sup (fun x => (elemIdx x).natAbs)
  obtain ⟨SN, hmem⟩ := exists_finset_abs_le N
  have hsub : S ⊆ SN := by
    intro x hx
    rw [hmem, abs_le]
    have hle : (elemIdx x).natAbs ≤ N := Finset.le_sup (f := fun x => (elemIdx x).natAbs) hx
    omega
  have hdist := hS SN hsub
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hsumm.sum_le_tsum SN (fun _ _ => by positivity))),
    neg_sub] at hdist
  have hnorm_sq : ‖f - truncLp N f‖ ^ 2 = ∑' x : Γ, ‖f x‖ ^ 2 - ∑ x ∈ SN, ‖f x‖ ^ 2 := by
    have h1 : ‖f - truncLp N f‖ ^ (2 : ℝ) = ∑' x : Γ, ‖(f - truncLp N f) x‖ ^ (2 : ℝ) :=
      lp.norm_rpow_eq_tsum (by norm_num) (f - truncLp N f)
    simp only [Real.rpow_two] at h1
    have hpt : ∀ x : Γ, ‖(f - truncLp N f) x‖ ^ 2 = if x ∈ SN then 0 else ‖f x‖ ^ 2 := by
      intro x
      rw [lp.coeFn_sub, Pi.sub_apply]
      dsimp [truncLp]
      by_cases hx : x ∈ SN
      · rw [if_pos hx, if_pos ((hmem x).mp hx)]; simp
      · rw [if_neg hx, if_neg (mt (hmem x).mpr hx)]; simp
    have hsplit := finset_sum_add_tsum_ite_not_mem (fun x => ‖f x‖ ^ 2) hsumm SN
    rw [h1, tsum_congr hpt]
    exact eq_sub_of_add_eq' hsplit
  refine ⟨N, ?_⟩
  rw [← hnorm_sq] at hdist
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hdist

private lemma upper_bound_trunc (a b : ℂ) (N : ℕ) (f : lp (fun _ : Γ => ℂ) 2) :
    ‖(a • leftReg u + b • leftReg v + 1) (truncLp N f)‖ ≤
      normFormula a b * ‖truncLp N f‖ := by
  set T := a • leftReg u + b • leftReg v + 1
  set g := truncLp N f
  set M := N + 1
  set sM := Finset.Icc (-(M : ℤ)) M
  set sN := Finset.Icc (-(N : ℤ)) N
  have hg_zero : ∀ x : Γ, (N : ℤ) < |elemIdx x| → g x = 0 := by
    intro x hx
    dsimp [g, truncLp]
    rw [if_neg (not_le.mpr hx)]
  have hT_zero_r0 : ∀ k : ℤ, (M : ℤ) < |k| → T g (r0 k) = 0 := by
    intro k hk
    dsimp [M] at hk
    rw [lt_abs] at hk
    rw [op_apply, u_inv_mul_r0, v_inv_mul_r0]
    have h1 : g (sr0 k) = 0 := hg_zero _ (by rw [elemIdx_sr0, lt_abs]; omega)
    have h2 : g (sr0 (k + 1)) = 0 := hg_zero _ (by rw [elemIdx_sr0, lt_abs]; omega)
    have h3 : g (r0 k) = 0 := hg_zero _ (by rw [elemIdx_r0, lt_abs]; omega)
    rw [h1, h2, h3]; ring
  have hT_zero_sr0 : ∀ k : ℤ, (M : ℤ) < |k| → T g (sr0 k) = 0 := by
    intro k hk
    dsimp [M] at hk
    rw [lt_abs] at hk
    rw [op_apply, u_inv_mul_sr0, v_inv_mul_sr0]
    have h1 : g (r0 k) = 0 := hg_zero _ (by rw [elemIdx_r0, lt_abs]; omega)
    have h2 : g (r0 (k - 1)) = 0 := hg_zero _ (by rw [elemIdx_r0, lt_abs]; omega)
    have h3 : g (sr0 k) = 0 := hg_zero _ (by rw [elemIdx_sr0, lt_abs]; omega)
    rw [h1, h2, h3]; ring
  have hg_norm : ‖g‖ ^ 2 = ∑ k ∈ sM, (‖g (r0 k)‖ ^ 2 + ‖g (sr0 k)‖ ^ 2) := by
    rw [lp_norm_sq_eq]
    have hr : ∑' k : ℤ, ‖g (r0 k)‖ ^ 2 = ∑ k ∈ sM, ‖g (r0 k)‖ ^ 2 :=
      tsum_eq_sum fun k hk => by
        have hk' : (M : ℤ) < |k| := by
          simp only [sM, Finset.mem_Icc, not_and, not_le] at hk
          rw [lt_abs]; omega
        have hkN : (N : ℤ) < |k| := by dsimp [M] at hk'; omega
        simp [hg_zero _ (by rw [elemIdx_r0]; exact hkN)]
    have hsr : ∑' k : ℤ, ‖g (sr0 k)‖ ^ 2 = ∑ k ∈ sM, ‖g (sr0 k)‖ ^ 2 :=
      tsum_eq_sum fun k hk => by
        have hk' : (M : ℤ) < |k| := by
          simp only [sM, Finset.mem_Icc, not_and, not_le] at hk
          rw [lt_abs]; omega
        have hkN : (N : ℤ) < |k| := by dsimp [M] at hk'; omega
        simp [hg_zero _ (by rw [elemIdx_sr0]; exact hkN)]
    rw [hr, hsr, Finset.sum_add_distrib]
  have hTg_norm : ‖T g‖ ^ 2 = ∑ k ∈ sM, (‖T g (r0 k)‖ ^ 2 + ‖T g (sr0 k)‖ ^ 2) := by
    rw [lp_norm_sq_eq]
    have hr : ∑' k : ℤ, ‖T g (r0 k)‖ ^ 2 = ∑ k ∈ sM, ‖T g (r0 k)‖ ^ 2 :=
      tsum_eq_sum fun k hk => by
        have hk' : (M : ℤ) < |k| := by
          simp only [sM, Finset.mem_Icc, not_and, not_le] at hk
          rw [lt_abs]; omega
        simp [hT_zero_r0 k hk']
    have hsr : ∑' k : ℤ, ‖T g (sr0 k)‖ ^ 2 = ∑ k ∈ sM, ‖T g (sr0 k)‖ ^ 2 :=
      tsum_eq_sum fun k hk => by
        have hk' : (M : ℤ) < |k| := by
          simp only [sM, Finset.mem_Icc, not_and, not_le] at hk
          rw [lt_abs]; omega
        simp [hT_zero_sr0 k hk']
    rw [hr, hsr, Finset.sum_add_distrib]
  set F₀ := fun θ : ℝ => ∑ k ∈ sM, g (r0 k) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
  set F₁ := fun θ : ℝ => ∑ k ∈ sM, g (sr0 k) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
  set G₀ := fun θ : ℝ => ∑ k ∈ sM, T g (r0 k) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
  set G₁ := fun θ : ℝ => ∑ k ∈ sM, T g (sr0 k) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
  have hF0_sub : ∀ θ : ℝ, F₀ θ = ∑ k ∈ sN, g (r0 k) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
    intro θ
    refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hk => ?_).symm
    have : (N : ℤ) < |k| := by
      simp only [Finset.mem_Icc, not_and, not_le] at hk
      rw [lt_abs]; omega
    simp [hg_zero _ (by rw [elemIdx_r0]; exact this)]
  have hF1_sub : ∀ θ : ℝ, F₁ θ = ∑ k ∈ sN, g (sr0 k) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
    intro θ
    refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hk => ?_).symm
    have : (N : ℤ) < |k| := by
      simp only [Finset.mem_Icc, not_and, not_le] at hk
      rw [lt_abs]; omega
    simp [hg_zero _ (by rw [elemIdx_sr0]; exact this)]
  have hshift_p : ∀ θ : ℝ,
      ∑ k ∈ sM, g (sr0 (k + 1)) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
        Complex.exp (-Complex.I * (θ : ℂ)) * F₁ θ := by
    intro θ
    have hsub : ∑ k ∈ sM, g (sr0 (k + 1)) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
        ∑ k ∈ Finset.Icc (-(N : ℤ) - 1) (N - 1),
          g (sr0 (k + 1)) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hk => ?_).symm
      have : (N : ℤ) < |k + 1| := by
        simp only [Finset.mem_Icc, not_and, not_le] at hk
        rw [lt_abs]; omega
      simp [hg_zero _ (by rw [elemIdx_sr0]; exact this)]
    rw [hsub, hF1_sub θ, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k + 1) (fun k hk => by
      simp only [Finset.mem_Icc, sN] at hk ⊢; omega)
      (fun _ _ _ _ h => by omega)
      (fun m hm => ⟨m - 1, by simp only [Finset.mem_Icc, sN] at hm ⊢; omega, by omega⟩)
      (fun k _ => ?_)
    have hexp : Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
        Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * ((k + 1 : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  have hshift_m : ∀ θ : ℝ,
      ∑ k ∈ sM, g (r0 (k - 1)) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) * F₀ θ := by
    intro θ
    have hsub : ∑ k ∈ sM, g (r0 (k - 1)) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
        ∑ k ∈ Finset.Icc (-(N : ℤ) + 1) (N + 1),
          g (r0 (k - 1)) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hk => ?_).symm
      have : (N : ℤ) < |k - 1| := by
        simp only [Finset.mem_Icc, not_and, not_le] at hk
        rw [lt_abs]; omega
      simp [hg_zero _ (by rw [elemIdx_r0]; exact this)]
    rw [hsub, hF0_sub θ, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - 1) (fun k hk => by
      simp only [Finset.mem_Icc, sN] at hk ⊢; omega)
      (fun _ _ _ _ h => by omega)
      (fun m hm => ⟨m + 1, by simp only [Finset.mem_Icc, sN] at hm ⊢; omega, by omega⟩)
      (fun k _ => ?_)
    have hexp : Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * ((k - 1 : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  have hG0 : ∀ θ : ℝ, G₀ θ = F₀ θ + (a + b * Complex.exp (-Complex.I * (θ : ℂ))) * F₁ θ := by
    intro θ
    dsimp [G₀]
    have hexp : ∀ k : ℤ, T g (r0 k) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
        g (r0 k) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) +
        a * (g (sr0 k) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) +
        b * (g (sr0 (k + 1)) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) := by
      intro k
      rw [op_apply, u_inv_mul_r0, v_inv_mul_r0]
      ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hshift_p θ]
    change F₀ θ + a * F₁ θ + b * (Complex.exp (-Complex.I * ↑θ) * F₁ θ) = _
    ring
  have hG1 : ∀ θ : ℝ, G₁ θ = (a + b * Complex.exp (Complex.I * (θ : ℂ))) * F₀ θ + F₁ θ := by
    intro θ
    dsimp [G₁]
    have hexp : ∀ k : ℤ, T g (sr0 k) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
        a * (g (r0 k) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) +
        b * (g (r0 (k - 1)) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) +
        g (sr0 k) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
      intro k
      rw [op_apply, u_inv_mul_sr0, v_inv_mul_sr0]
      ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hshift_m θ]
    change a * F₀ θ + b * (Complex.exp (Complex.I * ↑θ) * F₀ θ) + F₁ θ = _
    ring
  have hpt_le : ∀ θ : ℝ, ‖G₀ θ‖ ^ 2 + ‖G₁ θ‖ ^ 2 ≤ val2_fn a b * (‖F₀ θ‖ ^ 2 + ‖F₁ θ‖ ^ 2) := by
    intro θ
    rw [hG0 θ, hG1 θ]
    have hm := (normSq_add_normSq_le (a + b * Complex.exp (-Complex.I * (θ : ℂ)))
      (a + b * Complex.exp (Complex.I * (θ : ℂ))) (F₀ θ) (F₁ θ)).2
    have hev := theta_eval a b θ
    have hopt := opt_bound_and_attained a b |>.1 (Real.cos θ) (Real.neg_one_le_cos θ) (Real.cos_le_one θ)
    have hlam_le : (1 + (‖a + b * Complex.exp (-Complex.I * (θ : ℂ))‖ ^ 2 +
        ‖a + b * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2) / 2) +
        Real.sqrt ((1 + (‖a + b * Complex.exp (-Complex.I * (θ : ℂ))‖ ^ 2 +
          ‖a + b * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2) / 2) ^ 2 -
          ‖1 - (a + b * Complex.exp (-Complex.I * (θ : ℂ))) *
            (a + b * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) ≤ val2_fn a b := by
      have hev1 := hev.1
      have hev2 := hev.2
      rw [hev1] at hev2
      rw [hev1, hev2]
      exact hopt
    exact hm.trans (mul_le_mul_of_nonneg_right hlam_le (by positivity))
  have hintG0 : IntervalIntegrable (fun θ => ‖G₀ θ‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hintG1 : IntervalIntegrable (fun θ => ‖G₁ θ‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hintF0 : IntervalIntegrable (fun θ => ‖F₀ θ‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hintF1 : IntervalIntegrable (fun θ => ‖F₁ θ‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), (‖G₀ θ‖ ^ 2 + ‖G₁ θ‖ ^ 2) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), val2_fn a b * (‖F₀ θ‖ ^ 2 + ‖F₁ θ‖ ^ 2) :=
    intervalIntegral.integral_mono_on (by positivity) (hintG0.add hintG1)
      ((hintF0.add hintF1).const_mul _) (fun θ _ => hpt_le θ)
  rw [intervalIntegral.integral_add hintG0 hintG1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hintF0 hintF1,
      parseval_finite (fun k => T g (r0 k)) M,
      parseval_finite (fun k => T g (sr0 k)) M,
      parseval_finite (fun k => g (r0 k)) M,
      parseval_finite (fun k => g (sr0 k)) M] at hint_le
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsq_le : ‖T g‖ ^ 2 ≤ val2_fn a b * ‖g‖ ^ 2 := by
    rw [hTg_norm, hg_norm]
    simp only [Finset.sum_add_distrib]
    nlinarith only [hint_le, hpi]
  rw [normFormula_eq]
  have hsq_le' : ‖T g‖ ^ 2 ≤ (Real.sqrt (val2_fn a b) * ‖g‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (val2_nonneg a b)]; exact hsq_le
  exact le_of_sq_le_sq hsq_le' (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

private lemma r0_injective : Function.Injective r0 := by
  intro k₁ k₂ h
  have h1 : elemIdx (r0 k₁) = elemIdx (r0 k₂) := congrArg elemIdx h
  simpa only [elemIdx_r0] using h1

private lemma sr0_injective : Function.Injective sr0 := by
  intro k₁ k₂ h
  have h1 : elemIdx (sr0 k₁) = elemIdx (sr0 k₂) := congrArg elemIdx h
  simpa only [elemIdx_sr0] using h1

private lemma leftReg_norm_le (g : Γ) : ‖leftReg g‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f => ?_
  rw [one_mul]
  have hsq : ∀ h : lp (fun _ : Γ => ℂ) 2,
      ‖h‖ ^ (2 : ℝ) = ∑' x : Γ, ‖h x‖ ^ (2 : ℝ) :=
    fun h => lp.norm_rpow_eq_tsum (by norm_num) h
  have h1 : ‖leftReg g f‖ ^ (2 : ℝ) = ‖f‖ ^ (2 : ℝ) := by
    rw [hsq (leftReg g f), hsq f]
    exact (Equiv.mulLeft g⁻¹).tsum_eq (fun x => ‖f x‖ ^ (2 : ℝ))
  have h2 : ‖leftReg g f‖ ^ (2 : ℕ) ≤ ‖f‖ ^ (2 : ℕ) := by
    simpa only [Real.rpow_two] using h1.le
  exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) h2

private def waveFun (N : ℕ) (θ : ℝ) (w₀ w₁ : ℂ) (x : Γ) : ℂ :=
  let c : ℝ := (Real.sqrt (2 * (N : ℝ) + 1))⁻¹
  match dihedralSumEquiv x with
  | Sum.inl k => if |k| ≤ N then (c : ℂ) * w₀ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) else 0
  | Sum.inr k => if |k| ≤ N then (c : ℂ) * w₁ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) else 0

private lemma waveFun_r0 (N : ℕ) (θ : ℝ) (w₀ w₁ : ℂ) (k : ℤ) :
    waveFun N θ w₀ w₁ (r0 k) =
      if |k| ≤ N then ((Real.sqrt (2 * (N : ℝ) + 1))⁻¹ : ℂ) * w₀ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) else 0 := by
  simp [waveFun, dihedralSumEquiv, r0, z0ToInt, intToZ0]

private lemma waveFun_sr0 (N : ℕ) (θ : ℝ) (w₀ w₁ : ℂ) (k : ℤ) :
    waveFun N θ w₀ w₁ (sr0 k) =
      if |k| ≤ N then ((Real.sqrt (2 * (N : ℝ) + 1))⁻¹ : ℂ) * w₁ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) else 0 := by
  simp [waveFun, dihedralSumEquiv, sr0, z0ToInt, intToZ0]

private lemma waveFun_memℓp (N : ℕ) (θ : ℝ) (w₀ w₁ : ℂ) :
    Memℓp (waveFun N θ w₀ w₁) 2 := by
  have h0 : 0 < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff h0]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← dihedralSumEquiv.symm.summable_iff]
  apply Summable.sum
  · refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) N) fun k hk => ?_
    have hnot : ¬ |k| ≤ N := by
      simp only [Finset.mem_Icc, not_and, not_le] at hk
      rw [abs_le]; omega
    change ‖waveFun N θ w₀ w₁ (dihedralSumEquiv.symm (Sum.inl k))‖ ^ 2 = 0
    have hsymm : dihedralSumEquiv.symm (Sum.inl k) = r0 k := rfl
    rw [hsymm, waveFun_r0, if_neg hnot]
    simp
  · refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) N) fun k hk => ?_
    have hnot : ¬ |k| ≤ N := by
      simp only [Finset.mem_Icc, not_and, not_le] at hk
      rw [abs_le]; omega
    change ‖waveFun N θ w₀ w₁ (dihedralSumEquiv.symm (Sum.inr k))‖ ^ 2 = 0
    have hsymm : dihedralSumEquiv.symm (Sum.inr k) = sr0 k := rfl
    rw [hsymm, waveFun_sr0, if_neg hnot]
    simp

private def waveLp (N : ℕ) (θ : ℝ) (w₀ w₁ : ℂ) : lp (fun _ : Γ => ℂ) 2 :=
  ⟨waveFun N θ w₀ w₁, waveFun_memℓp N θ w₀ w₁⟩

private lemma wave_lower (a b : ℂ) (θ : ℝ) (w₀ w₁ : ℂ)
    (hw_norm : ‖w₀‖ ^ 2 + ‖w₁‖ ^ 2 = 1) (N : ℕ) (hN1 : 1 ≤ N) :
    let f := waveLp N θ w₀ w₁
    let z₁ := a + b * Complex.exp (-Complex.I * θ)
    let z₂ := a + b * Complex.exp (Complex.I * θ)
    ‖f‖ = 1 ∧
      ((2 * (N : ℝ) - 1) / (2 * (N : ℝ) + 1)) * (‖w₀ + z₁ * w₁‖ ^ 2 + ‖z₂ * w₀ + w₁‖ ^ 2) ≤
        ‖(a • leftReg u + b • leftReg v + 1) f‖ ^ 2 := by
  intro f z₁ z₂
  set T := a • leftReg u + b • leftReg v + 1
  set sN := Finset.Icc (-(N : ℤ)) N
  set D : ℝ := 2 * (N : ℝ) + 1
  have hD_pos : 0 < D := by positivity
  set c : ℝ := (Real.sqrt D)⁻¹
  have hc2 : c ^ 2 = D⁻¹ := by dsimp [c]; rw [inv_pow, Real.sq_sqrt hD_pos.le]
  have hf_r0 : ∀ k : ℤ, f (r0 k) =
      if |k| ≤ N then (c : ℂ) * w₀ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) else 0 := by
    intro k
    change waveFun N θ w₀ w₁ (r0 k) = _
    simpa [c, D] using waveFun_r0 N θ w₀ w₁ k
  have hf_sr0 : ∀ k : ℤ, f (sr0 k) =
      if |k| ≤ N then (c : ℂ) * w₁ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) else 0 := by
    intro k
    change waveFun N θ w₀ w₁ (sr0 k) = _
    simpa [c, D] using waveFun_sr0 N θ w₀ w₁ k
  have hexp_norm : ∀ k : ℤ, ‖Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))‖ = 1 := by
    intro k
    rw [show -Complex.I * (k : ℂ) * (θ : ℂ) = (((-(k * θ) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hcard : (sN.card : ℝ) = D := by
    have hc : sN.card = 2 * N + 1 := by
      dsimp [sN]; rw [Int.card_Icc]; omega
    rw [hc]; push_cast; rfl
  have hf_norm1 : ‖f‖ = 1 := by
    have hsq : ‖f‖ ^ 2 = 1 := by
      rw [lp_norm_sq_eq]
      have hr : ∑' k : ℤ, ‖f (r0 k)‖ ^ 2 = ∑ k ∈ sN, ‖f (r0 k)‖ ^ 2 :=
        tsum_eq_sum fun k hk => by
          have : ¬ |k| ≤ N := by
            simp only [sN, Finset.mem_Icc, not_and, not_le] at hk
            rw [abs_le]; omega
          simp [hf_r0, this]
      have hsr : ∑' k : ℤ, ‖f (sr0 k)‖ ^ 2 = ∑ k ∈ sN, ‖f (sr0 k)‖ ^ 2 :=
        tsum_eq_sum fun k hk => by
          have : ¬ |k| ≤ N := by
            simp only [sN, Finset.mem_Icc, not_and, not_le] at hk
            rw [abs_le]; omega
          simp [hf_sr0, this]
      rw [hr, hsr, ← Finset.sum_add_distrib]
      have hterm : ∀ k ∈ sN, ‖f (r0 k)‖ ^ 2 + ‖f (sr0 k)‖ ^ 2 = D⁻¹ := by
        intro k hk
        have hk' : |k| ≤ N := by
          simp only [sN, Finset.mem_Icc] at hk
          rw [abs_le]; omega
        rw [hf_r0, hf_sr0, if_pos hk', if_pos hk']
        simp only [norm_mul, hexp_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ c)]
        rw [mul_pow, mul_pow, ← mul_add, hw_norm, mul_one, hc2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ hD_pos.ne']
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg f])
  refine ⟨hf_norm1, ?_⟩
  set sN1 := Finset.Icc (-((N - 1 : ℕ) : ℤ)) ((N - 1 : ℕ) : ℤ)
  have hcard1 : (sN1.card : ℝ) = 2 * (N : ℝ) - 1 := by
    have hc : sN1.card = 2 * (N - 1) + 1 := by
      dsimp [sN1]; rw [Int.card_Icc]; omega
    rw [hc]
    have hcast : ((2 * (N - 1) + 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hN1]
      push_cast; ring
    exact hcast
  have hsumm_Tf : Summable (fun x : Γ => ‖T f x‖ ^ 2) := lp_summable_sq (T f)
  have hsumm_r : Summable (fun k : ℤ => ‖T f (r0 k)‖ ^ 2) :=
    hsumm_Tf.comp_injective r0_injective
  have hsumm_sr : Summable (fun k : ℤ => ‖T f (sr0 k)‖ ^ 2) :=
    hsumm_Tf.comp_injective sr0_injective
  have hsum_le_r : ∑ k ∈ sN1, ‖T f (r0 k)‖ ^ 2 ≤ ∑' k : ℤ, ‖T f (r0 k)‖ ^ 2 :=
    hsumm_r.sum_le_tsum sN1 (fun _ _ => by positivity)
  have hsum_le_sr : ∑ k ∈ sN1, ‖T f (sr0 k)‖ ^ 2 ≤ ∑' k : ℤ, ‖T f (sr0 k)‖ ^ 2 :=
    hsumm_sr.sum_le_tsum sN1 (fun _ _ => by positivity)
  have hterm1 : ∀ k ∈ sN1, ‖T f (r0 k)‖ ^ 2 + ‖T f (sr0 k)‖ ^ 2 =
      D⁻¹ * (‖w₀ + z₁ * w₁‖ ^ 2 + ‖z₂ * w₀ + w₁‖ ^ 2) := by
    intro k hk
    have hk0 : |k| ≤ N := by
      simp only [sN1, Finset.mem_Icc] at hk
      rw [abs_le]; omega
    have hkp : |k + 1| ≤ N := by
      simp only [sN1, Finset.mem_Icc] at hk
      rw [abs_le]; omega
    have hkm : |k - 1| ≤ N := by
      simp only [sN1, Finset.mem_Icc] at hk
      rw [abs_le]; omega
    have hTr : T f (r0 k) = (c : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) * (w₀ + z₁ * w₁) := by
      rw [op_apply, u_inv_mul_r0, v_inv_mul_r0, hf_sr0, hf_sr0, hf_r0,
        if_pos hk0, if_pos hkp, if_pos hk0]
      have hexp1 : Complex.exp (-Complex.I * ((k + 1 : ℤ) : ℂ) * (θ : ℂ)) =
          Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp1]; dsimp [z₁]; ring
    have hTsr : T f (sr0 k) = (c : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) * (z₂ * w₀ + w₁) := by
      rw [op_apply, u_inv_mul_sr0, v_inv_mul_sr0, hf_r0, hf_r0, hf_sr0,
        if_pos hk0, if_pos hkm, if_pos hk0]
      have hexp2 : Complex.exp (-Complex.I * ((k - 1 : ℤ) : ℂ) * (θ : ℂ)) =
          Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp2]; dsimp [z₂]; ring
    rw [hTr, hTsr, norm_mul, norm_mul, norm_mul, norm_mul, hexp_norm, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ c),
      mul_pow, mul_pow, ← mul_add, hc2]
  calc ((2 * (N : ℝ) - 1) / (2 * (N : ℝ) + 1)) * (‖w₀ + z₁ * w₁‖ ^ 2 + ‖z₂ * w₀ + w₁‖ ^ 2)
      = (sN1.card : ℝ) * (D⁻¹ * (‖w₀ + z₁ * w₁‖ ^ 2 + ‖z₂ * w₀ + w₁‖ ^ 2)) := by
        rw [hcard1]; dsimp [D]; ring
    _ = ∑ k ∈ sN1, (‖T f (r0 k)‖ ^ 2 + ‖T f (sr0 k)‖ ^ 2) := by
        rw [Finset.sum_congr rfl hterm1, Finset.sum_const, nsmul_eq_mul]
    _ = (∑ k ∈ sN1, ‖T f (r0 k)‖ ^ 2) + ∑ k ∈ sN1, ‖T f (sr0 k)‖ ^ 2 := Finset.sum_add_distrib
    _ ≤ (∑' k : ℤ, ‖T f (r0 k)‖ ^ 2) + ∑' k : ℤ, ‖T f (sr0 k)‖ ^ 2 := add_le_add hsum_le_r hsum_le_sr
    _ = ‖T f‖ ^ 2 := (lp_norm_sq_eq (T f)).symm

theorem OMA.solution : type_of% @OMA.S_mo_423166.main := by
  intro a b
  set T := a • leftReg u + b • leftReg v + 1
  have hupper : ∀ f : lp (fun _ : Γ => ℂ) 2, ‖T f‖ ≤ normFormula a b * ‖f‖ := by
    intro f
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hT_op : ‖T‖ ≤ ‖a‖ + ‖b‖ + 1 := by
      calc ‖a • leftReg u + b • leftReg v + 1‖
          ≤ ‖a • leftReg u + b • leftReg v‖ + ‖(1 : lp (fun _ : Γ => ℂ) 2 →L[ℂ] _)‖ :=
            norm_add_le _ _
        _ ≤ ‖a • leftReg u‖ + ‖b • leftReg v‖ + 1 := by
            gcongr
            · exact norm_add_le _ _
            · exact ContinuousLinearMap.norm_id_le
        _ ≤ ‖a‖ * ‖leftReg u‖ + ‖b‖ * ‖leftReg v‖ + 1 := by
            gcongr
            · exact norm_smul_le a (leftReg u)
            · exact norm_smul_le b (leftReg v)
        _ ≤ ‖a‖ * 1 + ‖b‖ * 1 + 1 := by
            gcongr
            · exact leftReg_norm_le u
            · exact leftReg_norm_le v
        _ = ‖a‖ + ‖b‖ + 1 := by ring
    set K := ‖a‖ + ‖b‖ + 1
    have hK_pos : 0 < K := by positivity
    obtain ⟨N, hN⟩ := exists_truncLp_sub_lt f (div_pos hε hK_pos)
    calc ‖T f‖ = ‖T (truncLp N f) + T (f - truncLp N f)‖ := by
          rw [← map_add, add_sub_cancel]
      _ ≤ ‖T (truncLp N f)‖ + ‖T (f - truncLp N f)‖ := norm_add_le _ _
      _ ≤ normFormula a b * ‖truncLp N f‖ + ‖T‖ * ‖f - truncLp N f‖ :=
          add_le_add (upper_bound_trunc a b N f) (T.le_opNorm _)
      _ ≤ normFormula a b * ‖f‖ + K * (ε / K) :=
          add_le_add (mul_le_mul_of_nonneg_left (truncLp_norm_le N f) (by rw [normFormula_eq]; positivity))
            (mul_le_mul hT_op hN.le (norm_nonneg _) hK_pos.le)
      _ = normFormula a b * ‖f‖ + ε := by field_simp [hK_pos.ne']
  refine ContinuousLinearMap.opNorm_eq_of_bounds (by rw [normFormula_eq]; positivity)
    hupper fun C hC hCb => ?_
  obtain ⟨t_opt, ht1, ht2, ht_eq⟩ := (opt_bound_and_attained a b).2
  set θ := Real.arccos t_opt
  have hcos : Real.cos θ = t_opt := Real.cos_arccos ht1 ht2
  set z₁ := a + b * Complex.exp (-Complex.I * θ)
  set z₂ := a + b * Complex.exp (Complex.I * θ)
  obtain ⟨w₀, w₁, hw_norm, hw_eq⟩ := normSq_add_normSq_attained z₁ z₂
  have hlam_eq : (1 + (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) / 2) +
      Real.sqrt ((1 + (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) / 2) ^ 2 - ‖1 - z₁ * z₂‖ ^ 2) = val2_fn a b := by
    have hev := theta_eval a b θ
    rw [hcos] at hev
    have hev1 := hev.1
    have hev2 := hev.2
    rw [hev1] at hev2
    rw [hev1, hev2, ht_eq]
  rw [hlam_eq] at hw_eq
  have hwave_norm : ∀ N : ℕ, 1 ≤ N →
      ∃ f : lp (fun _ : Γ => ℂ) 2, ‖f‖ = 1 ∧
        ((2 * (N : ℝ) - 1) / (2 * (N : ℝ) + 1)) * val2_fn a b ≤ ‖T f‖ ^ 2 := by
    intro N hN1
    obtain ⟨hf1, hTf⟩ := wave_lower a b θ w₀ w₁ hw_norm N hN1
    rw [hw_eq] at hTf
    exact ⟨waveLp N θ w₀ w₁, hf1, hTf⟩
  have hval_le : val2_fn a b ≤ C ^ 2 := by
    by_contra hlt
    push Not at hlt
    have hdiff_pos : 0 < val2_fn a b - C ^ 2 := sub_pos.mpr hlt
    obtain ⟨N, hN⟩ := exists_nat_gt (val2_fn a b / (val2_fn a b - C ^ 2))
    set N' := max N 1
    obtain ⟨f, hf1, hTf⟩ := hwave_norm N' (le_max_right _ _)
    have hCb' : ‖T f‖ ^ 2 ≤ C ^ 2 := by
      have := hCb f; rw [hf1, mul_one] at this
      exact sq_le_sq' (by linarith [norm_nonneg (T f)]) this
    have h1 : C ^ 2 < ((2 * (N' : ℝ) - 1) / (2 * (N' : ℝ) + 1)) * val2_fn a b := by
      have hN_lt : val2_fn a b / (val2_fn a b - C ^ 2) < N' :=
        lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
      have hD_pos : 0 < 2 * (N' : ℝ) + 1 := by positivity
      rw [div_mul_eq_mul_div, lt_div_iff₀ hD_pos]
      have hmul : val2_fn a b < (N' : ℝ) * (val2_fn a b - C ^ 2) :=
        (div_lt_iff₀ hdiff_pos).mp hN_lt
      nlinarith only [hmul, val2_nonneg a b]
    linarith only [h1, hTf, hCb']
  rw [normFormula_eq]
  exact Real.sqrt_le_iff.mpr ⟨hC, hval_le⟩

end
