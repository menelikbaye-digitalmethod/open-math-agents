import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2

/-! Good reduction local L-factor and prime-power recurrence for rational elliptic curves. -/

namespace OMA.WeakBSDS2

open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2

lemma card_point_map_equiv {k₁ k₂ : Type*} [CommRing k₁] [CommRing k₂]
    (e : k₁ ≃+* k₂) (W : WeierstrassCurve k₁) :
    Nat.card W.toAffine.Point = Nat.card (W.map e.toRingHom).toAffine.Point :=
  Nat.card_congr
    { toFun := fun | .zero => .zero | .some x y h => .some (e x) (e y) ((W.toAffine.map_nonsingular e.injective x y).mpr h)
      invFun := fun
        | .zero => .zero
        | .some x y h => .some (e.symm x) (e.symm y) <| by
            simpa using (W.toAffine.map_nonsingular (f := e.toRingHom) e.injective (e.symm x) (e.symm y)).mp (by simpa using h)
      left_inv := by rintro (_ | _) <;> simp
      right_inv := by rintro (_ | _) <;> simp }

lemma card_point_variableChange {k : Type*} [CommRing k] [Nontrivial k]
    (C : VariableChange k) (W : WeierstrassCurve k) [W.IsElliptic] :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let fx (D : VariableChange k) (x : k) := x * D.u ^ 2 + D.r
  let fy (D : VariableChange k) (x y : k) := y * D.u ^ 3 + x * D.s * D.u ^ 2 + D.t
  have hix : ∀ (D : VariableChange k) x, fx D⁻¹ (fx D x) = x := fun D x => by
    simp only [fx, VariableChange.inv_def]; linear_combination x * pow_mul_pow_eq_one 2 D.u.mul_inv
  have hiy : ∀ (D : VariableChange k) x y, fy D⁻¹ (fx D x) (fy D x y) = y := fun D x y => by
    simp only [fx, fy, VariableChange.inv_def]; linear_combination y * pow_mul_pow_eq_one 3 D.u.mul_inv
  have hns : ∀ (D : VariableChange k) (V : WeierstrassCurve k) [V.IsElliptic] x y,
      (D • V).toAffine.Nonsingular x y → V.toAffine.Nonsingular (fx D x) (fy D x y) := by
    intro D V _ x y h
    have : (D • V).toAffine.IsElliptic := inferInstanceAs (D • V).IsElliptic
    have : V.toAffine.IsElliptic := inferInstanceAs V.IsElliptic
    have heq := Affine.equation_iff_nonsingular.mpr h
    let T (a b : k) : VariableChange k := ⟨1, a, 0, b⟩
    let S : VariableChange k := ⟨D.u, 0, D.s, 0⟩
    have hm : T x y * D = S * T (fx D x) (fy D x y) := by ext <;> simp [T, S, fx, fy, VariableChange.mul_def]
    rw [Affine.equation_iff_variableChange, Affine.equation_zero] at heq
    change (T x y • (D • V)).a₆ = 0 at heq
    rw [← mul_smul, hm, mul_smul] at heq
    have ha6 : (S • (T (fx D x) (fy D x y) • V)).a₆ = (D.u⁻¹ ^ 6 : kˣ) * (T (fx D x) (fy D x y) • V).a₆ := by
      simp [S, variableChange_a₆]
    rw [ha6, Units.mul_right_eq_zero] at heq
    exact Affine.equation_iff_nonsingular.mp <|
      (Affine.equation_iff_variableChange (W := V.toAffine) _ _).mpr (Affine.equation_zero.mpr heq)
  exact Nat.card_congr
    { toFun := fun | .zero => .zero | .some x y h => .some (fx C x) (fy C x y) (hns C W x y h)
      invFun := fun | .zero => .zero | .some x y h => .some (fx C⁻¹ x) (fy C⁻¹ x y) (hns C⁻¹ (C • W) x y (by rwa [inv_smul_smul]))
      left_inv := by rintro (_ | ⟨x, y, h⟩) <;> simp [hix, hiy]
      right_inv := by
        rintro (_ | ⟨x, y, h⟩)
        · rfl
        · have hx := hix C⁻¹ x; have hy := hiy C⁻¹ x y; rw [inv_inv] at hx hy; simp [hx, hy] }

lemma exists_variableChange_of_unit_Δ {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W₁ W₂ : WeierstrassCurve R) (D : VariableChange K) (hD : D • (W₁⁄K) = W₂⁄K)
    (hΔ₁ : (maximalIdeal R).valuation K (algebraMap R K W₁.Δ) = 1)
    (hΔ₂ : (maximalIdeal R).valuation K (algebraMap R K W₂.Δ) = 1) :
    ∃ DR : VariableChange R, DR • W₁ = W₂ := by
  set v := (maximalIdeal R).valuation K
  have hle : ∀ r : R, v (algebraMap R K r) ≤ 1 := (maximalIdeal R).valuation_le_one
  have hm : ∀ {a b : K} {M}, v a ≤ 1 → v b ≤ M → v (a * b) ≤ M := fun ha hb => by
    rw [map_mul]; exact (mul_le_mul' ha hb).trans (by rw [one_mul])
  have ha : ∀ {a b : K} {M}, v a ≤ M → v b ≤ M → v (a + b) ≤ M := fun x y => (v.map_add _ _).trans (max_le x y)
  have hs' : ∀ {a b : K} {M}, v a ≤ M → v b ≤ M → v (a - b) ≤ M := fun x y => (v.map_sub _ _).trans (max_le x y)
  have hpow : ∀ {x : K} {n : ℕ}, 1 ≤ n → v (x ^ (n + 1)) ≤ max 1 (v x ^ n) → v x ≤ 1 := by
    intro x n hn h; by_contra hgt; push Not at hgt
    have hlt : max 1 (v x ^ n) < v x ^ (n + 1) := max_lt (one_lt_pow₀ hgt (by omega))
      (by rw [pow_succ]; exact lt_mul_of_one_lt_right (pow_pos (zero_lt_one.trans hgt) n) hgt)
    exact not_le_of_gt hlt (by rwa [map_pow] at h)
  have hu : v (D.u : K) = 1 := by
    have h12 : v (D.u : K)⁻¹ ^ 12 = 1 := by
      have h := congrArg (fun W : WeierstrassCurve K => v W.Δ) hD
      simpa [variableChange_Δ, baseChange, map_Δ, Units.val_inv_eq_inv_val, hΔ₁, hΔ₂] using h
    have h1 : v (D.u : K)⁻¹ = 1 := by
      rcases lt_trichotomy (v (D.u : K)⁻¹) 1 with hlt | heq | hgt
      · exact absurd h12 (pow_lt_one₀ zero_le hlt (by decide) : v (D.u : K)⁻¹ ^ 12 < 1).ne
      · exact heq
      · exact absurd h12 (one_lt_pow₀ hgt (by decide)).ne'
    have hmul : v (D.u : K) * v (D.u : K)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ D.u.ne_zero, map_one]
    rwa [h1, mul_one] at hmul
  have hup : ∀ n : ℕ, v ((D.u : K) ^ n) ≤ 1 := fun n => by rw [map_pow, hu, one_pow]
  have hr : v D.r ≤ 1 := by
    apply hpow (n := 3) (by decide)
    have h6 := congrArg WeierstrassCurve.b₆ hD; rw [variableChange_b₆] at h6
    have h8 := congrArg WeierstrassCurve.b₈ hD; rw [variableChange_b₈] at h8
    have hr4 : D.r ^ 4 = (D.u : K) ^ 6 * (W₂⁄K).b₆ * D.r - (D.u : K) ^ 8 * (W₂⁄K).b₈ +
        (W₁⁄K).b₄ * D.r ^ 2 + 2 * ((W₁⁄K).b₆ * D.r) + (W₁⁄K).b₈ := by
      linear_combination D.r * ((D.u : K) ^ 6) * h6 - ((D.u : K) ^ 8) * h8 +
        ((W₁⁄K).b₈ + 3 * D.r * (W₁⁄K).b₆ + 3 * D.r ^ 2 * (W₁⁄K).b₄ + D.r ^ 3 * (W₁⁄K).b₂ + 3 * D.r ^ 4) *
          pow_mul_pow_eq_one 8 D.u.mul_inv -
        D.r * ((W₁⁄K).b₆ + 2 * D.r * (W₁⁄K).b₄ + D.r ^ 2 * (W₁⁄K).b₂ + 4 * D.r ^ 3) *
          pow_mul_pow_eq_one 6 D.u.mul_inv
    rw [hr4]
    have hM1 : (1 : WithZero (Multiplicative ℤ)) ≤ max 1 (v D.r ^ 3) := le_max_left _ _
    have hMr : v D.r ≤ max 1 (v D.r ^ 3) := by
      rcases le_or_gt (v D.r) 1 with h | h
      · exact h.trans hM1
      · exact (le_self_pow₀ h.le (by decide)).trans (le_max_right _ _)
    have hMr2 : v (D.r ^ 2) ≤ max 1 (v D.r ^ 3) := by
      rw [map_pow]; rcases le_or_gt (v D.r) 1 with h | h
      · exact (pow_le_one₀ zero_le h).trans hM1
      · exact (pow_le_pow_right₀ h.le (by decide)).trans (le_max_right _ _)
    exact ha (ha (ha (hs' (hm (hm (hup 6) (by simpa [baseChange] using hle W₂.b₆)) hMr)
      (le_trans (hm (hup 8) (by simpa [baseChange] using hle W₂.b₈)) hM1))
      (hm (by simpa [baseChange] using hle W₁.b₄) hMr2))
      (hm (by simpa [map_ofNat] using hle 2) (hm (by simpa [baseChange] using hle W₁.b₆) hMr)))
      (le_trans (by simpa [baseChange] using hle W₁.b₈) hM1)
  have hrp : ∀ n : ℕ, v (D.r ^ n) ≤ 1 := fun n => by rw [map_pow]; exact pow_le_one₀ zero_le hr
  have hs : v D.s ≤ 1 := by
    apply hpow (n := 1) (by decide)
    have h := congrArg WeierstrassCurve.a₂ hD; rw [variableChange_a₂] at h
    have ha2 : D.s ^ 2 = (W₁⁄K).a₂ - (W₁⁄K).a₁ * D.s + 3 * D.r - (D.u : K) ^ 2 * (W₂⁄K).a₂ := by
      linear_combination -((D.u : K) ^ 2) * h +
        ((W₁⁄K).a₂ - D.s * (W₁⁄K).a₁ + 3 * D.r - D.s ^ 2) * pow_mul_pow_eq_one 2 D.u.mul_inv
    rw [ha2, pow_one]
    have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ max 1 (v D.s) := le_max_left _ _
    exact hs' (ha (hs' (le_trans (hle W₁.a₂) h1) (hm (hle W₁.a₁) (le_max_right _ _)))
      (le_trans (hm (by simpa [map_ofNat] using hle 3) hr) h1)) (le_trans (hm (hup 2) (hle W₂.a₂)) h1)
  have ht : v D.t ≤ 1 := by
    apply hpow (n := 1) (by decide)
    have h := congrArg WeierstrassCurve.a₆ hD; rw [variableChange_a₆] at h
    have ha6 : D.t ^ 2 = (W₁⁄K).a₆ + D.r * (W₁⁄K).a₄ + D.r ^ 2 * (W₁⁄K).a₂ + D.r ^ 3 -
        (W₁⁄K).a₃ * D.t - D.r * ((W₁⁄K).a₁ * D.t) - (D.u : K) ^ 6 * (W₂⁄K).a₆ := by
      linear_combination -((D.u : K) ^ 6) * h +
        ((W₁⁄K).a₆ + D.r * (W₁⁄K).a₄ + D.r ^ 2 * (W₁⁄K).a₂ + D.r ^ 3 - D.t * (W₁⁄K).a₃ - D.t ^ 2 -
          D.r * D.t * (W₁⁄K).a₁) * pow_mul_pow_eq_one 6 D.u.mul_inv
    rw [ha6, pow_one]
    have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ max 1 (v D.t) := le_max_left _ _
    exact hs' (hs' (hs' (ha (ha (ha (le_trans (hle W₁.a₆) h1) (le_trans (hm hr (hle W₁.a₄)) h1))
      (le_trans (hm (hrp 2) (hle W₁.a₂)) h1)) (le_trans (hrp 3) h1))
      (hm (hle W₁.a₃) (le_max_right _ _))) (hm hr (hm (hle W₁.a₁) (le_max_right _ _))))
      (le_trans (hm (hup 6) (hle W₂.a₆)) h1)
  obtain ⟨uR, huR⟩ := exists_lift_of_le_one hu.le
  obtain ⟨uR', huR'⟩ := exists_lift_of_le_one (show v (D.u : K)⁻¹ ≤ 1 by rw [map_inv₀, hu, inv_one])
  obtain ⟨rR, hrR⟩ := exists_lift_of_le_one hr
  obtain ⟨sR, hsR⟩ := exists_lift_of_le_one hs
  obtain ⟨tR, htR⟩ := exists_lift_of_le_one ht
  have hinj := IsFractionRing.injective R K
  let uU : Rˣ := ⟨uR, uR',
    hinj (by rw [map_mul, huR, huR', mul_inv_cancel₀ D.u.ne_zero, map_one]),
    hinj (by rw [map_mul, huR', huR, inv_mul_cancel₀ D.u.ne_zero, map_one])⟩
  refine ⟨⟨uU, rR, sR, tR⟩, ?_⟩
  have hK : ((VariableChange.mk uU rR sR tR • W₁)⁄K) = W₂⁄K := by
    rw [baseChange, ← map_variableChange,
      show (VariableChange.mk uU rR sR tR).map (algebraMap R K) = D by
        ext <;> simp [VariableChange.map, uU, huR, hrR, hsR, htR]]
    exact hD
  ext
  · exact hinj (congrArg WeierstrassCurve.a₁ hK)
  · exact hinj (congrArg WeierstrassCurve.a₂ hK)
  · exact hinj (congrArg WeierstrassCurve.a₃ hK)
  · exact hinj (congrArg WeierstrassCurve.a₄ hK)
  · exact hinj (congrArg WeierstrassCurve.a₆ hK)

end OMA.WeakBSDS2

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2.H3 := by
  intro E _ W C hC p hp hpΔ
  open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2 OMA.WeakBSDS2 in
  have : Fact p.Prime := ⟨hp⟩
  let P : Nat.Primes := ⟨p, hp⟩
  let v₀ : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm P
  let R := v₀.adicCompletionIntegers ℚ
  let K := v₀.adicCompletion ℚ
  let EK : WeierstrassCurve K := (E : WeierstrassCurve ℚ)⁄K
  let W' : WeierstrassCurve K := EK.minimal R
  let WR : WeierstrassCurve R := W.map (Int.castRingHom R)
  let WK : WeierstrassCurve K := WR⁄K
  have hpeq : ((Rat.HeightOneSpectrum.primesEquiv v₀ : Nat.Primes) : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ P)
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v₀ : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v₀).2⟩
  let e : IsLocalRing.ResidueField R ≃+* ZMod p :=
    ((IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v₀).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).trans (ZMod.ringEquivCongr hpeq)
  have hcard : Nat.card (IsLocalRing.ResidueField R) = p := by rw [card_residueField, hpeq]
  have hCK : C.map (algebraMap ℚ K) • EK = WK := by
    change C.map (algebraMap ℚ K) • ((E : WeierstrassCurve ℚ).map (algebraMap ℚ K)) =
      (W.map (Int.castRingHom R)).map (algebraMap R K)
    rw [map_variableChange, hC, map_map, map_map]; congr 1; exact RingHom.ext_int _ _
  have hΔ_WK : (maximalIdeal R).valuation K WK.Δ = 1 := by
    rw [show WK.Δ = algebraMap R K WR.Δ by simp [WK, baseChange]]
    refine le_antisymm ((maximalIdeal R).valuation_le_one _) (le_of_not_gt fun hlt => hpΔ ?_)
    have hz := congrArg e ((IsLocalRing.residue_eq_zero_iff WR.Δ).mpr
      ((HeightOneSpectrum.valuation_lt_one_iff_mem _ _).mp hlt))
    rw [map_zero] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd W.Δ p).mp (by simpa [WR] using hz)
  let D : VariableChange K := C.map (algebraMap ℚ K) * (EK.exists_isMinimal R).choose⁻¹
  have hD : D • W' = WK := by
    change (C.map (algebraMap ℚ K) * (EK.exists_isMinimal R).choose⁻¹) • ((EK.exists_isMinimal R).choose • EK) = WK
    rw [mul_smul, inv_smul_smul, hCK]
  have hWK_int : IsIntegral R WK := ⟨⟨WR, rfl⟩⟩
  have hgood : W'.HasGoodReduction R := ⟨by
    have h2 : (valuation_Δ_aux R (D • W') : WithZero (Multiplicative ℤ)) = 1 := by
      rw [hD, valuation_Δ_aux_eq_of_isIntegral, hΔ_WK]
    have h3 : (valuation_Δ_aux R W' : WithZero (Multiplicative ℤ)) = 1 :=
      le_antisymm (valuation_Δ_aux R W').2 <| le_of_not_gt fun hlt => not_le_of_gt hlt <| by
        have hge := (inferInstance : IsMinimal R W').val_Δ_maximal.2 (by dsimp only; rwa [hD])
          (show (valuation_Δ_aux R ((1 : VariableChange K) • W') : WithZero (Multiplicative ℤ)) ≤ _ by
            rw [one_smul, h2]; exact hlt.le)
        change (valuation_Δ_aux R (D • W') : WithZero (Multiplicative ℤ)) ≤
          (valuation_Δ_aux R ((1 : VariableChange K) • W') : WithZero (Multiplicative ℤ)) at hge
        rwa [h2, one_smul] at hge
    rwa [valuation_Δ_aux_eq_of_isIntegral] at h3⟩
  obtain ⟨DR, hDR⟩ := exists_variableChange_of_unit_Δ (W'.integralModel R) WR D
    (by rwa [baseChange_integralModel_eq]) (by rw [integralModel_Δ_eq]; exact hgood.goodReduction)
    (by simpa [WK, baseChange] using hΔ_WK)
  have hred_eq : (DR.map (e.toRingHom.comp (IsLocalRing.residue R))) • ((W'.reduction R).map e.toRingHom) =
      W.map (Int.castRingHom (ZMod p)) := by
    change (DR.map (e.toRingHom.comp (IsLocalRing.residue R))) •
      (((W'.integralModel R).map (IsLocalRing.residue R)).map e.toRingHom) = _
    rw [map_map, map_variableChange, hDR, map_map]; congr 1; exact RingHom.ext_int _ _
  have : (W'.reduction R).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hgood
  have : ((W'.reduction R).map e.toRingHom).IsElliptic := by
    rw [isElliptic_iff, map_Δ]; exact ((W'.reduction R).isElliptic_iff.mp inferInstance).map e.toRingHom
  have hcard_pt : Nat.card (W'.reduction R).toAffine.Point =
      Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point := by
    rw [card_point_map_equiv e (W'.reduction R), ← hred_eq, card_point_variableChange]
  set a : ℤ := (p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)
  have hpoly : EK.localPolynomial R = 1 - Polynomial.C a * Polynomial.X + Polynomial.C (p : ℤ) * Polynomial.X ^ 2 := by
    unfold localPolynomial; rw [if_pos hgood, hcard, hcard_pt]
  obtain ⟨-, h1, hrec⟩ := coeff_of_quadratic_mul_eq_one a (p : ℤ) (EK.localPowerSeries R) <| by
    rw [← hpoly]; exact PowerSeries.mul_invOfUnit _ 1 (by rw [hpoly]; simp)
  have hpow : ∀ k, (E : WeierstrassCurve ℚ).LFunction (p ^ k) = PowerSeries.coeff k (EK.localPowerSeries R) :=
    LFunction_prime_pow (E : WeierstrassCurve ℚ) P
  have hEp : E.LFunction p = a := by have h := hpow 1; rw [pow_one] at h; exact h.trans h1
  refine ⟨hEp, fun k => ?_⟩
  rw [hEp, hpow, hpow, hpow]
  exact hrec k
