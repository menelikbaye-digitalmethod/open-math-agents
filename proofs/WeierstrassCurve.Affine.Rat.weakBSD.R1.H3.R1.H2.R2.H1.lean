import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2

/-!
# Invariance of the L-function of a rational elliptic curve under variable changes

Direct proof of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H1`:
1. Over a field, an admissible variable change preserves the point count of an elliptic curve and
   preserves splitting of the split-multiplicative node quadratic.
2. Over a DVR `R` with fraction field `K`, any variable change between two minimal models lifts to
   `VariableChange R` (unit scale from maximality of `v(Δ)`, then `r, s, t` by integral closure
   via monic quartic/quadratic relations).
3. An integral variable change preserves `v(Δ)`, `v(c₄)`, and descends to the special fiber, so
   good / split-multiplicative / multiplicative reduction and the local Euler polynomial are all
   invariant; applying this at every finite place gives `(C • E).LFunction = E.LFunction`.
-/

open WeierstrassCurve Polynomial IsLocalRing IsDedekindDomain.HeightOneSpectrum

private noncomputable def nodePoly {R : Type*} [CommRing R] (W : WeierstrassCurve R) : R[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X - C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

private lemma point_card_change {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
    (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let e : F × F ≃ F × F := {
    toFun p := (C.u ^ 2 * p.1 + C.r, C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t)
    invFun p := ((p.1 - C.r) / C.u ^ 2, (p.2 - C.s * (p.1 - C.r) - C.t) / C.u ^ 3)
    left_inv p := Prod.ext (by simp) (by simp; field_simp; ring)
    right_inv p := by ext <;> (simp; field_simp; ring) }
  have hns (p : F × F) : (C • W).toAffine.Nonsingular p.1 p.2 ↔ W.toAffine.Nonsingular (e p).1 (e p).2 := by
    have h : (⟨1, p.1, 0, p.2⟩ : VariableChange F) * C = ⟨C.u, 0, C.s, 0⟩ * ⟨1, (e p).1, 0, (e p).2⟩ := by
      ext <;> simp [e, VariableChange.mul_def] <;> ring
    rw [← Affine.equation_iff_nonsingular, Affine.equation_iff_variableChange, Affine.equation_zero,
      ← Affine.equation_iff_nonsingular, Affine.equation_iff_variableChange, Affine.equation_zero,
      ← mul_smul, h, mul_smul]
    simp [variableChange_a₆]
  exact Nat.card_congr <| (C • W).toAffine.nonsingularPointEquiv.trans <|
    (e.subtypeEquiv hns).optionCongr.trans W.toAffine.nonsingularPointEquiv.symm

private lemma nodePoly_splits_iff {F : Type*} [Field F] (W : WeierstrassCurve F) (V : VariableChange F) :
    (nodePoly (V • W)).Splits ↔ (nodePoly W).Splits := by
  have fw (U : WeierstrassCurve F) (C' : VariableChange F) (h : (nodePoly U).Splits) :
      (nodePoly (C' • U)).Splits := by
    have hq (a b c u s v : F) :
        C v * (C a * X ^ 2 + C b * X - C c).comp (C u * X + C s) =
        C (v * a * u ^ 2) * X ^ 2 + C (v * (2 * a * u * s + b * u)) * X -
          C (v * (c - a * s ^ 2 - b * s)) := by
      simp only [sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp, map_mul, map_add,
        map_sub, map_pow, map_ofNat]
      ring
    have heq : nodePoly (C' • U) = C ((C'.u : F)⁻¹) ^ 6 * (nodePoly U).comp (C (C'.u : F) * X + C C'.s) := by
      rw [← map_pow, nodePoly, nodePoly, hq]
      simp only [variableChange_c₄, variableChange_a₁, variableChange_a₂, variableChange_b₂,
        variableChange_b₄, variableChange_b₆, Units.val_inv_eq_inv_val]
      congr 3 <;> congr 1 <;> (field_simp <;> unfold WeierstrassCurve.c₄ <;> ring)
    rw [heq]
    exact ((Splits.C _).pow _).mul (h.comp_of_natDegree_le_one (by compute_degree))
  exact ⟨fun h ↦ by simpa using fw (V • W) V⁻¹ h, fw W V⟩

private lemma localPolynomial_change (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] (J : VariableChange K) :
    (J • W).localPolynomial R = W.localPolynomial R := by
  classical
  let U := W.minimal R
  let V := (J • W).minimal R
  let D := ((J • W).exists_isMinimal R).choose * J * (W.exists_isMinimal R).choose⁻¹
  have hD : D • U = V := by simp [D, U, V, minimal, mul_smul]
  have : U.IsElliptic := by unfold U minimal; infer_instance
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hle (A : WeierstrassCurve K) [IsMinimal R A] (G : VariableChange K) [IsIntegral R (G • A)] :
      v (G • A).Δ ≤ v A.Δ := by
    have h : valuation_Δ_aux R (G • A) ≤ valuation_Δ_aux R ((1 : VariableChange K) • A) :=
      le_of_not_gt fun h ↦ (maximalFor_iff_forall_gt.mp (IsMinimal.val_Δ_maximal (R := R) (W := A))).2 h inferInstance
    rw [one_smul] at h
    change (valuation_Δ_aux R (G • A)).val ≤ (valuation_Δ_aux R A).val at h
    simpa only [valuation_Δ_aux_eq_of_isIntegral] using h
  have hDi : D⁻¹ • V = U := by rw [← hD, inv_smul_smul]
  have : IsIntegral R (D • U) := hD ▸ inferInstance
  have : IsIntegral R (D⁻¹ • V) := hDi ▸ inferInstance
  have hΔD : v (D • U).Δ = v U.Δ :=
    le_antisymm (hle U D) (by simpa only [hDi, hD] using hle V D⁻¹)
  have hΔ : v V.Δ = v U.Δ := hD ▸ hΔD
  rw [variableChange_Δ, map_mul, map_pow] at hΔD
  have huV : v (D.u : K) = 1 := by
    have hp : v ((D.u⁻¹ : Kˣ) : K) ^ 12 = 1 :=
      mul_right_cancel₀ ((map_ne_zero v).mpr U.isUnit_Δ.ne_zero) (by simpa using hΔD)
    simpa [v, Units.val_inv_eq_inv_val] using (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
  obtain ⟨u, hu⟩ : ∃ u : Rˣ, algebraMap R K (u : R) = (D.u : K) := by
    have lift (x : Kˣ) (hv : v (x : K) = 1) (hint : IsLocalization.IsInteger R (x : K)) :
        ∃ w : Rˣ, algebraMap R K (w : R) = x := by
      obtain ⟨a, ha⟩ := hint
      exact ⟨(notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp (ha ▸ hv))).unit, ha⟩
    rcases ValuationRing.isInteger_or_isInteger R (D.u : K) with h | h
    · exact lift D.u huV h
    · obtain ⟨w, hw⟩ := lift D.u⁻¹ (by simpa [v, Units.val_inv_eq_inv_val] using huV)
        (by simpa [Units.val_inv_eq_inv_val] using h)
      exact ⟨w⁻¹, by simp [hw, Units.val_inv_eq_inv_val]⟩
  let UI := U.integralModel R
  let VI := V.integralModel R
  have hw : D • UI⁄K = VI⁄K := by simpa only [UI, VI, baseChange_integralModel_eq] using hD
  obtain ⟨r, hr⟩ : ∃ r : R, algebraMap R K r = D.r := by
    refine IsIntegrallyClosed.isIntegral_iff.mp
      ⟨X ^ 4 - (C UI.b₄ * X ^ 2 + C (2 * UI.b₆ + (u : R) ^ 6 * VI.b₆) * X +
        C (UI.b₈ - (u : R) ^ 8 * VI.b₈)), monic_X_pow_sub (by compute_degree; decide), ?_⟩
    have hq : D.r ^ 4 = (UI⁄K).b₄ * D.r ^ 2 + (2 * (UI⁄K).b₆ + (D.u : K) ^ 6 * (D • UI⁄K).b₆) * D.r +
        ((UI⁄K).b₈ - (D.u : K) ^ 8 * (D • UI⁄K).b₈) := by
      rw [variableChange_b₆, variableChange_b₈, Units.val_inv_eq_inv_val]; field_simp; ring
    rw [hw] at hq
    simpa [baseChange, hu, map_ofNat] using sub_eq_zero.mpr hq
  have lift2 (x : K) (a b : R) (h : x ^ 2 = algebraMap R K a * x + algebraMap R K b) :
      ∃ y : R, algebraMap R K y = x :=
    IsIntegrallyClosed.isIntegral_iff.mp
      ⟨X ^ 2 - (C a * X + C b), monic_X_pow_sub (by compute_degree; decide), by
        simpa using sub_eq_zero.mpr h⟩
  obtain ⟨s, hs⟩ := lift2 D.s (-UI.a₁) (UI.a₂ + 3 * r - (u : R) ^ 2 * VI.a₂) <| by
    simp only [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat, hu, hr]
    change _ = _ + (_ - _ * (VI⁄K).a₂)
    rw [← hw, variableChange_a₂, Units.val_inv_eq_inv_val]
    simp only [baseChange, map_a₁, map_a₂]; field_simp; ring
  obtain ⟨t, ht⟩ := lift2 D.t (-UI.a₃ - r * UI.a₁)
      (UI.a₆ + r * UI.a₄ + r ^ 2 * UI.a₂ + r ^ 3 - (u : R) ^ 6 * VI.a₆) <| by
    simp only [map_sub, map_add, map_mul, map_neg, map_pow, hu, hr]
    change _ = _ + (_ - _ * (VI⁄K).a₆)
    rw [← hw, variableChange_a₆, Units.val_inv_eq_inv_val]
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]; field_simp; ring
  let C' : VariableChange R := ⟨u, r, s, t⟩
  have hC' : C'.map (algebraMap R K) = D := VariableChange.ext (Units.ext hu) hr hs ht
  have hi : C' • UI = VI := WeierstrassCurve.map_injective (IsFractionRing.injective R K) <| by
    change (C' • UI).map (algebraMap R K) = VI⁄K
    rw [← map_variableChange, hC']; exact hw
  have hred : V.reduction R = C'.map (residue R) • U.reduction R := by
    rw [reduction, reduction, map_variableChange, hi]
  have hc4 : v V.c₄ = v U.c₄ := by
    rw [← hD, variableChange_c₄, map_mul, map_pow]
    simp [v, Units.val_inv_eq_inv_val, huV]
  have hU : IsMinimal R U := inferInstance
  have hV : IsMinimal R V := inferInstance
  have hgood : V.HasGoodReduction R ↔ U.HasGoodReduction R := by
    simp [hasGoodReduction_iff, v, hΔ, hU, hV]
  have hmult : V.HasMultiplicativeReduction R ↔ U.HasMultiplicativeReduction R := by
    simp [hasMultiplicativeReduction_iff, v, hΔ, hc4, hU, hV]
  have hsplit : V.HasSplitMultiplicativeReduction R ↔ U.HasSplitMultiplicativeReduction R := by
    simp only [hasSplitMultiplicativeReduction_iff, hmult]
    refine exists_congr fun _ ↦ ?_
    change ((nodePoly VI).map (residue R)).Splits ↔ ((nodePoly UI).map (residue R)).Splits
    have hmap (A : WeierstrassCurve R) : (nodePoly A).map (residue R) = nodePoly (A.map (residue R)) := by
      simp [nodePoly, map_ofNat]
    rw [hmap, hmap]
    change (nodePoly (V.reduction R)).Splits ↔ (nodePoly (U.reduction R)).Splits
    exact hred ▸ nodePoly_splits_iff (U.reduction R) (C'.map (residue R))
  unfold localPolynomial
  simp only [show (J • W).minimal R = V from rfl, show W.minimal R = U from rfl, hgood, hsplit, hmult]
  split_ifs with hg
  · have : (U.reduction R).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
    rw [hred, point_card_change]
  all_goals rfl

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2.H1 := by
  intro (E : WeierstrassCurve ℚ) hE C
  refine congrArg ArithmeticFunction.eulerProduct (funext fun p ↦ ?_)
  have : (E.baseChange (p.adicCompletion ℚ)).IsElliptic := by unfold baseChange; infer_instance
  change ((C • E).map (algebraMap ℚ (p.adicCompletion ℚ))).localEulerFactor
    (p.adicCompletionIntegers ℚ) = _
  rw [← map_variableChange]
  simp only [localEulerFactor, localPowerSeries, localPolynomial_change]
  rfl
