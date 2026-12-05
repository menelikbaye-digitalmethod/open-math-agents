import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1
import Mathlib

/-
Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H1.R1.H1:
the L-function of an elliptic curve over Q does not depend on the Weierstrass model.

At each prime the local polynomial is read off a minimal model, chosen by `Classical.choose`,
so the two curves may use different minimal models. Two minimal models over a DVR have
the same discriminant valuation. Hence the scaling factor `u` of the change of variables is
a unit, and `r`, `s`, `t` are integral: each is a root of a monic polynomial over `R`
(Silverman VII.1.3; for `r` divide by 4 or by 3, one of which is a unit in the local ring).
So the integral models, and their reductions, are related by a change of variables. This
preserves the reduction type, the number of points, and the splitting of the quadratic for
split multiplicative reduction, since u^6 P'(T) = P(u T + s).
-/


namespace OMA.LInv

open WeierstrassCurve

variable {F : Type*} [Field F]

lemma equation_smul (W : WeierstrassCurve F) (D : VariableChange F) (x y : F) :
    (D • W).toAffine.Equation x y ↔
      W.toAffine.Equation (D.u ^ 2 * x + D.r) (D.u ^ 3 * y + D.s * D.u ^ 2 * x + D.t) := by
  have hu : (D.u : F) ≠ 0 := D.u.ne_zero
  have hi : ((D.u⁻¹ : Fˣ) : F) = (D.u : F)⁻¹ := Units.val_inv_eq_inv_val _
  rw [Affine.equation_iff', Affine.equation_iff']
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, hi]
  constructor
  · intro h
    have := congrArg (fun z => (D.u : F) ^ 6 * z) h
    simp only [mul_zero] at this
    rw [← this]
    field_simp
    ring
  · intro h
    have e : ∀ z : F, (D.u : F) ^ 6 * z = 0 → z = 0 := fun z hz =>
      (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hu)
    apply e
    rw [← h]
    field_simp
    ring

lemma card_point_smul (W : WeierstrassCurve F) [W.IsElliptic] (D : VariableChange F) :
    Nat.card (D • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hu : (D.u : F) ≠ 0 := D.u.ne_zero
  let f : (D • W).toAffine.Point → W.toAffine.Point := fun P =>
    match P with
    | .zero => .zero
    | .some x y h =>
      .some _ _ (Affine.equation_iff_nonsingular.mp ((equation_smul W D x y).mp
        (Affine.equation_iff_nonsingular.mpr h)))
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hxy
    · rfl
    · simp [f] at hxy
    · simp [f] at hxy
    · simp only [f, Affine.Point.some.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have hx : x = x' := by
        have := h1
        have h2u : (D.u : F) ^ 2 ≠ 0 := pow_ne_zero _ hu
        have := add_right_cancel this
        exact mul_left_cancel₀ h2u this
      subst hx
      have hy : y = y' := by
        have := add_right_cancel (add_right_cancel h2)
        exact mul_left_cancel₀ (pow_ne_zero _ hu) this
      subst hy
      rfl
  · rintro (_ | ⟨X, Y, h⟩)
    · exact ⟨.zero, rfl⟩
    · let x := (D.u : F)⁻¹ ^ 2 * (X - D.r)
      let y := (D.u : F)⁻¹ ^ 3 * (Y - D.s * (X - D.r) - D.t)
      have hX : (D.u : F) ^ 2 * x + D.r = X := by simp only [x]; field_simp; ring
      have hY : (D.u : F) ^ 3 * y + D.s * (D.u : F) ^ 2 * x + D.t = Y := by
        simp only [x, y]; field_simp; ring
      have heq : (D • W).toAffine.Equation x y := by
        rw [equation_smul, hX, hY]
        exact Affine.equation_iff_nonsingular.mpr h
      refine ⟨.some _ _ (Affine.equation_iff_nonsingular.mp heq), ?_⟩
      simp only [f, Affine.Point.some.injEq]
      exact ⟨hX, hY⟩

open Polynomial in
/-- The quadratic whose splitting decides split multiplicative reduction. -/
noncomputable def splitPoly (V : WeierstrassCurve F) : F[X] :=
  C V.c₄ * X ^ 2 + C (V.a₁ * V.c₄) * X - C (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄)

open Polynomial in
lemma splitPoly_smul (V : WeierstrassCurve F) (D : VariableChange F) :
    C ((D.u : F) ^ 6) * splitPoly (D • V) =
      (splitPoly V).comp (C (D.u : F) * X + C D.s) := by
  have hu : (D.u : F) ≠ 0 := D.u.ne_zero
  have hi : ((D.u⁻¹ : Fˣ) : F) = (D.u : F)⁻¹ := Units.val_inv_eq_inv_val _
  set u : F := (D.u : F) with hu_def
  have e2 : u ^ 6 * (D • V).c₄ = V.c₄ * u ^ 2 := by
    rw [variableChange_c₄, hi]; field_simp
  have e1 : u ^ 6 * ((D • V).a₁ * (D • V).c₄) = 2 * V.c₄ * u * D.s + V.a₁ * V.c₄ * u := by
    rw [variableChange_c₄, variableChange_a₁, hi]; field_simp; ring
  have e0 : u ^ 6 * (54 * (D • V).b₆ - 3 * (D • V).b₂ * (D • V).b₄ + (D • V).a₂ * (D • V).c₄) =
      (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄) - V.c₄ * D.s ^ 2 - V.a₁ * V.c₄ * D.s := by
    rw [variableChange_c₄, variableChange_b₂, variableChange_b₄, variableChange_b₆,
      variableChange_a₂, hi]
    simp only [c₄, b₂, b₄, b₆]
    field_simp
    ring
  calc C (u ^ 6) * splitPoly (D • V)
      = C (u ^ 6 * (D • V).c₄) * X ^ 2 + C (u ^ 6 * ((D • V).a₁ * (D • V).c₄)) * X -
          C (u ^ 6 * (54 * (D • V).b₆ - 3 * (D • V).b₂ * (D • V).b₄ +
            (D • V).a₂ * (D • V).c₄)) := by
        simp only [splitPoly, map_mul]; ring
    _ = C (V.c₄ * u ^ 2) * X ^ 2 + C (2 * V.c₄ * u * D.s + V.a₁ * V.c₄ * u) * X -
          C ((54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄) - V.c₄ * D.s ^ 2 -
            V.a₁ * V.c₄ * D.s) := by rw [e2, e1, e0]
    _ = _ := by
        simp only [splitPoly, sub_comp, add_comp, mul_comp, C_comp, X_comp, pow_comp,
          map_mul, map_add, map_sub, map_pow, map_ofNat, ofNat_comp]
        ring

open Polynomial in
lemma splits_splitPoly_smul (V : WeierstrassCurve F) (D : VariableChange F) :
    (splitPoly (D • V)).Splits ↔ (splitPoly V).Splits := by
  have hu : (D.u : F) ≠ 0 := D.u.ne_zero
  have key := splitPoly_smul V D
  have hdeg1 : (C (D.u : F) * X + C D.s).degree ≤ 1 := by compute_degree!
  constructor
  · intro h
    have h1 : (C ((D.u : F) ^ 6) * splitPoly (D • V)).Splits := h.C_mul _
    rw [key] at h1
    have h2 := h1.comp_of_degree_le_one
      (g := C (D.u : F)⁻¹ * (X - C D.s)) (by compute_degree!)
    have hc : (C (D.u : F) * X + C D.s).comp (C (D.u : F)⁻¹ * (X - C D.s)) = X := by
      simp only [add_comp, mul_comp, C_comp, X_comp]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hu, C_1, one_mul]; ring
    rwa [comp_assoc, hc, comp_X] at h2
  · intro h
    have h1 := (h.comp_of_degree_le_one hdeg1).C_mul ((D.u : F) ^ 6)⁻¹
    rwa [← key, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (pow_ne_zero _ hu), C_1, one_mul] at h1

section DVR

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDedekindDomain

lemma mem_of_val_le_one {x : K}
    (h : (IsDiscreteValuationRing.maximalIdeal R).valuation K x ≤ 1) :
    ∃ y : R, algebraMap R K y = x := by
  have hall : ∀ w : HeightOneSpectrum R, w.valuation K x ≤ 1 := by
    intro w
    have : w = IsDiscreteValuationRing.maximalIdeal R := by
      ext1
      exact IsLocalRing.eq_maximalIdeal w.isMaximal
    rwa [this]
  obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hall
  exact ⟨y, hy⟩

lemma val_Δ_eq {W₁ W₂ : WeierstrassCurve K} (D : VariableChange K) (hD : W₂ = D • W₁)
    [h₁ : IsMinimal R W₁] [h₂ : IsMinimal R W₂] :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K W₂.Δ =
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W₁.Δ := by
  have m₁ := h₁.val_Δ_maximal
  have m₂ := h₂.val_Δ_maximal
  have i₂ : IsIntegral R W₂ := inferInstance
  have i₁ : IsIntegral R W₁ := inferInstance
  have p₁ : IsIntegral R (D • W₁) := hD ▸ i₂
  have back : D⁻¹ • W₂ = W₁ := by rw [hD, smul_smul, inv_mul_cancel, one_smul]
  have p₂ : IsIntegral R (D⁻¹ • W₂) := back ▸ i₁
  have a : valuation_Δ_aux R W₁ ≤ valuation_Δ_aux R W₂ →
      valuation_Δ_aux R W₂ ≤ valuation_Δ_aux R W₁ := by
    have := m₁.2 p₁
    simp only [one_smul, ← hD] at this
    exact this
  have b : valuation_Δ_aux R W₂ ≤ valuation_Δ_aux R W₁ →
      valuation_Δ_aux R W₁ ≤ valuation_Δ_aux R W₂ := by
    have := m₂.2 p₂
    simp only [one_smul, back] at this
    exact this
  have e : valuation_Δ_aux R W₂ = valuation_Δ_aux R W₁ := by
    rcases le_total (valuation_Δ_aux R W₁) (valuation_Δ_aux R W₂) with h | h
    · exact le_antisymm (a h) h
    · exact le_antisymm h (b h)
  have := congrArg Subtype.val e
  rwa [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral] at this


open Polynomial in
lemma lift_of_quad {x : K} (a b : R)
    (h : x ^ 2 + algebraMap R K a * x + algebraMap R K b = 0) :
    ∃ y : R, algebraMap R K y = x :=
  IsIntegrallyClosed.isIntegral_iff.mp
    ⟨X ^ 2 + C a * X + C b, by monicity!, by simpa [eval₂_add, eval₂_mul] using h⟩

open Polynomial in
lemma lift_of_cubic {x : K} (a b c : R)
    (h : x ^ 3 + algebraMap R K a * x ^ 2 + algebraMap R K b * x + algebraMap R K c = 0) :
    ∃ y : R, algebraMap R K y = x :=
  IsIntegrallyClosed.isIntegral_iff.mp
    ⟨X ^ 3 + C a * X ^ 2 + C b * X + C c, by monicity!, by simpa [eval₂_add, eval₂_mul] using h⟩

open Polynomial in
lemma lift_of_quartic {x : K} (a b c d : R)
    (h : x ^ 4 + algebraMap R K a * x ^ 3 + algebraMap R K b * x ^ 2 + algebraMap R K c * x +
      algebraMap R K d = 0) :
    ∃ y : R, algebraMap R K y = x :=
  IsIntegrallyClosed.isIntegral_iff.mp
    ⟨X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d, by monicity!,
      by simpa [eval₂_add, eval₂_mul] using h⟩

lemma exists_lift {W₁ W₂ : WeierstrassCurve K} (D : VariableChange K) (hD : W₂ = D • W₁)
    [IsMinimal R W₁] [IsMinimal R W₂] (hΔ : W₁.Δ ≠ 0) :
    ∃ D' : VariableChange R, D'.map (algebraMap R K) = D := by
  set v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have hi : ((D.u⁻¹ : Kˣ) : K) = (D.u : K)⁻¹ := Units.val_inv_eq_inv_val _
  have hu : (D.u : K) ≠ 0 := D.u.ne_zero
  -- the scaling factor is a unit of `R`
  have hval := val_Δ_eq R D hD
  have hΔ2 : W₂.Δ = (D.u : K)⁻¹ ^ 12 * W₁.Δ := by rw [hD, variableChange_Δ, hi]
  have hv0 : v W₁.Δ ≠ 0 := (Valuation.ne_zero_iff _).mpr hΔ
  have hpow : v (D.u : K)⁻¹ ^ 12 = 1 := by
    rw [hΔ2, map_mul, map_pow] at hval
    exact mul_right_cancel₀ hv0 (hval.trans (one_mul _).symm)
  have hvi : v (D.u : K)⁻¹ = 1 := by
    rcases lt_trichotomy (v (D.u : K)⁻¹) 1 with h | h | h
    · exact absurd hpow (pow_lt_one₀ zero_le h (by norm_num)).ne
    · exact h
    · exact absurd hpow (one_lt_pow₀ h (by norm_num)).ne'
  have hvu : v (D.u : K) = 1 := by
    have := map_mul v (D.u : K) (D.u : K)⁻¹
    rw [mul_inv_cancel₀ hu, map_one, hvi, mul_one] at this
    exact this.symm
  obtain ⟨u₀, hu₀⟩ := mem_of_val_le_one R hvu.le
  obtain ⟨u₁, hu₁⟩ := mem_of_val_le_one R hvi.le
  have h01 : u₀ * u₁ = 1 := by
    apply IsFractionRing.injective R K
    rw [map_mul, hu₀, hu₁, mul_inv_cancel₀ hu, map_one]
  -- integral coefficients
  have a₁₁ := integralModel_a₁_eq R W₁
  have a₂₁ := integralModel_a₂_eq R W₁
  have a₃₁ := integralModel_a₃_eq R W₁
  have a₄₁ := integralModel_a₄_eq R W₁
  have a₆₁ := integralModel_a₆_eq R W₁
  have b₂₁ := integralModel_b₂_eq R W₁
  have b₄₁ := integralModel_b₄_eq R W₁
  have b₆₁ := integralModel_b₆_eq R W₁
  have b₈₁ := integralModel_b₈_eq R W₁
  have a₂₂ := integralModel_a₂_eq R W₂
  have a₆₂ := integralModel_a₆_eq R W₂
  have b₆₂ := integralModel_b₆_eq R W₂
  have b₈₂ := integralModel_b₈_eq R W₂
  -- relations
  have k6 : (D.u : K) ^ 6 * W₂.b₆ =
      W₁.b₆ + 2 * D.r * W₁.b₄ + D.r ^ 2 * W₁.b₂ + 4 * D.r ^ 3 := by
    rw [hD, variableChange_b₆, hi]; field_simp
  have k8 : (D.u : K) ^ 8 * W₂.b₈ =
      W₁.b₈ + 3 * D.r * W₁.b₆ + 3 * D.r ^ 2 * W₁.b₄ + D.r ^ 3 * W₁.b₂ + 3 * D.r ^ 4 := by
    rw [hD, variableChange_b₈, hi]; field_simp
  have k2 : (D.u : K) ^ 2 * W₂.a₂ = W₁.a₂ - D.s * W₁.a₁ + 3 * D.r - D.s ^ 2 := by
    rw [hD, variableChange_a₂, hi]; field_simp
  have k6' : (D.u : K) ^ 6 * W₂.a₆ = W₁.a₆ + D.r * W₁.a₄ + D.r ^ 2 * W₁.a₂ + D.r ^ 3 -
      D.t * W₁.a₃ - D.t ^ 2 - D.r * D.t * W₁.a₁ := by
    rw [hD, variableChange_a₆, hi]; field_simp
  -- `r` is integral
  obtain ⟨r₀, hr₀⟩ : ∃ y : R, algebraMap R K y = D.r := by
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := (3 : R)) (b := -2) (by norm_num) with
      h3 | h2
    · obtain ⟨w, hw⟩ := h3.exists_left_inv
      apply lift_of_quartic R (w * (integralModel R W₁).b₂) (integralModel R W₁).b₄ (integralModel R W₁).b₆ (w * ((integralModel R W₁).b₈ - u₀ ^ 8 * (integralModel R W₂).b₈))
      have hw' : (algebraMap R K w) * 3 = 1 := by
        have := congrArg (algebraMap R K) hw
        simp only [map_mul, map_one, map_ofNat] at this
        exact this
      simp only [map_mul, map_sub, map_pow, b₂₁, b₄₁, b₆₁, b₈₁, b₈₂, hu₀]
      linear_combination (-(algebraMap R K w)) * k8 - (D.r ^ 4 + W₁.b₄ * D.r ^ 2 + W₁.b₆ * D.r) * hw'
    · obtain ⟨w, hw⟩ := (h2.neg.mul h2.neg).exists_left_inv
      apply lift_of_cubic R (w * (integralModel R W₁).b₂) (w * 2 * (integralModel R W₁).b₄) (w * ((integralModel R W₁).b₆ - u₀ ^ 6 * (integralModel R W₂).b₆))
      have hw' : (algebraMap R K w) * 4 = 1 := by
        have := congrArg (algebraMap R K) hw
        simp only [map_mul, map_neg, map_one, map_ofNat] at this
        linear_combination this
      simp only [map_mul, map_sub, map_pow, map_ofNat, b₂₁, b₄₁, b₆₁, b₆₂, hu₀]
      linear_combination (-(algebraMap R K w)) * k6 - D.r ^ 3 * hw'
  -- `s` is integral
  obtain ⟨s₀, hs₀⟩ : ∃ y : R, algebraMap R K y = D.s := by
    apply lift_of_quad R (integralModel R W₁).a₁ (-((integralModel R W₁).a₂ + 3 * r₀ - u₀ ^ 2 * (integralModel R W₂).a₂))
    simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat, a₁₁, a₂₁, a₂₂, hu₀, hr₀]
    linear_combination k2
  -- `t` is integral
  obtain ⟨t₀, ht₀⟩ : ∃ y : R, algebraMap R K y = D.t := by
    apply lift_of_quad R ((integralModel R W₁).a₃ + r₀ * (integralModel R W₁).a₁)
      (-((integralModel R W₁).a₆ + r₀ * (integralModel R W₁).a₄ + r₀ ^ 2 * (integralModel R W₁).a₂ + r₀ ^ 3 - u₀ ^ 6 * (integralModel R W₂).a₆))
    simp only [map_mul, map_sub, map_add, map_neg, map_pow, a₁₁, a₂₁, a₃₁, a₄₁, a₆₁, a₆₂, hu₀,
      hr₀]
    linear_combination k6'
  refine ⟨⟨⟨u₀, u₁, h01, by rw [mul_comm, h01]⟩, r₀, s₀, t₀⟩, ?_⟩
  ext
  · simp [hu₀]
  · exact hr₀
  · exact hs₀
  · exact ht₀


lemma integralModel_smul {W₁ W₂ : WeierstrassCurve K} [IsIntegral R W₁] [IsIntegral R W₂]
    (D' : VariableChange R) (hD : W₂ = D'.map (algebraMap R K) • W₁) :
    integralModel R W₂ = D' • integralModel R W₁ := by
  apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
  show (integralModel R W₂).map (algebraMap R K) = (D' • integralModel R W₁).map (algebraMap R K)
  rw [← map_variableChange]
  have e₁ := baseChange_integralModel_eq R W₁
  have e₂ := baseChange_integralModel_eq R W₂
  simp only [baseChange] at e₁ e₂
  rw [e₁, e₂, hD]

lemma reduction_smul {W₁ W₂ : WeierstrassCurve K} [IsMinimal R W₁] [IsMinimal R W₂]
    (D' : VariableChange R) (hD : W₂ = D'.map (algebraMap R K) • W₁) :
    W₂.reduction R = D'.map (IsLocalRing.residue R) • W₁.reduction R := by
  simp only [reduction]
  rw [integralModel_smul R D' hD, map_variableChange]

open Polynomial in
lemma map_splitPoly (V : WeierstrassCurve R) :
    Polynomial.map (algebraMap R (IsLocalRing.ResidueField R))
      (C V.c₄ * X ^ 2 + C (V.a₁ * V.c₄) * X - C (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄)) =
    splitPoly (V.map (IsLocalRing.residue R)) := by
  rw [← IsLocalRing.ResidueField.algebraMap_eq]
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, map_C,
    Polynomial.map_pow, map_X]
  simp only [splitPoly, map_c₄, map_a₁, map_a₂, map_b₂, map_b₄, map_b₆]
  simp only [map_mul, map_sub, map_add, map_ofNat]

lemma val_unit_eq_one (a : Rˣ) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K (a : R)) = 1 := by
  set v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have h1 : v (algebraMap R K (a : R)) ≤ 1 := HeightOneSpectrum.valuation_le_one _ _
  have h2 : v (algebraMap R K ((a⁻¹ : Rˣ) : R)) ≤ 1 := HeightOneSpectrum.valuation_le_one _ _
  have h3 : v (algebraMap R K (a : R)) * v (algebraMap R K ((a⁻¹ : Rˣ) : R)) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  by_contra hne
  have hlt : v (algebraMap R K (a : R)) < 1 := lt_of_le_of_ne h1 hne
  have := mul_lt_one_of_lt_of_le hlt h2
  rw [h3] at this
  exact lt_irrefl _ this

lemma localPolynomial_smul (W : WeierstrassCurve K) (C : VariableChange K) (hΔ : W.Δ ≠ 0) :
    (C • W).localPolynomial R = W.localPolynomial R := by
  set M₁ := W.minimal R with hM₁
  set M₂ := (C • W).minimal R with hM₂
  set D₁ := (W.exists_isMinimal R).choose
  set D₂ := ((C • W).exists_isMinimal R).choose
  have e₁ : M₁ = D₁ • W := rfl
  have e₂ : M₂ = D₂ • C • W := rfl
  have hD : M₂ = (D₂ * C * D₁⁻¹) • M₁ := by
    rw [e₂, e₁, smul_smul, smul_smul, mul_assoc (D₂ * C), inv_mul_cancel, mul_one]
  have hΔ₁ : M₁.Δ ≠ 0 := by
    rw [e₁, variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
  obtain ⟨D', hD'⟩ := exists_lift R (D₂ * C * D₁⁻¹) hD hΔ₁
  rw [← hD'] at hD
  have hval := val_Δ_eq R _ hD
  have hred := reduction_smul R D' hD
  have hc₄ : (IsDiscreteValuationRing.maximalIdeal R).valuation K M₂.c₄ =
      (IsDiscreteValuationRing.maximalIdeal R).valuation K M₁.c₄ := by
    rw [hD, variableChange_c₄, map_mul, map_pow]
    have : (((D'.map (algebraMap R K)).u⁻¹ : Kˣ) : K) =
        algebraMap R K ((D'.u⁻¹ : Rˣ) : R) := by simp
    rw [this, val_unit_eq_one, one_pow, one_mul]
  have hgood : M₂.HasGoodReduction R ↔ M₁.HasGoodReduction R := by
    rw [hasGoodReduction_iff, hasGoodReduction_iff, hval]
    exact ⟨fun h => ⟨inferInstance, h.2⟩, fun h => ⟨inferInstance, h.2⟩⟩
  have hmult : M₂.HasMultiplicativeReduction R ↔ M₁.HasMultiplicativeReduction R := by
    rw [hasMultiplicativeReduction_iff, hasMultiplicativeReduction_iff, hval, hc₄]
    exact ⟨fun h => ⟨inferInstance, h.2⟩, fun h => ⟨inferInstance, h.2⟩⟩
  have hsplit : M₂.HasSplitMultiplicativeReduction R ↔
      M₁.HasSplitMultiplicativeReduction R := by
    have hP : splitPoly ((integralModel R M₂).map (IsLocalRing.residue R)) =
        splitPoly (D'.map (IsLocalRing.residue R) •
          (integralModel R M₁).map (IsLocalRing.residue R)) := by
      simp only [reduction] at hred
      rw [hred]
    rw [hasSplitMultiplicativeReduction_iff, hasSplitMultiplicativeReduction_iff]
    constructor
    · rintro ⟨hm, hs⟩
      refine ⟨hmult.mp hm, ?_⟩
      have hs' : (splitPoly ((integralModel R M₂).map (IsLocalRing.residue R))).Splits := by
        convert hs using 1
        exact (map_splitPoly R _).symm
      rw [hP, splits_splitPoly_smul] at hs'
      convert hs' using 1
      exact map_splitPoly R _
    · rintro ⟨hm, hs⟩
      refine ⟨hmult.mpr hm, ?_⟩
      have hs' : (splitPoly ((integralModel R M₁).map (IsLocalRing.residue R))).Splits := by
        convert hs using 1
        exact (map_splitPoly R _).symm
      rw [← splits_splitPoly_smul _ (D'.map (IsLocalRing.residue R)), ← hP] at hs'
      convert hs' using 1
      exact map_splitPoly R _
  unfold localPolynomial
  by_cases hg : M₁.HasGoodReduction R
  · have hg' := hgood.mpr hg
    have hell : (M₁.reduction R).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
    rw [if_pos hg, if_pos hg', hred, card_point_smul]
  · have hg' : ¬ M₂.HasGoodReduction R := fun h => hg (hgood.mp h)
    rw [if_neg hg, if_neg hg']
    by_cases hs : M₁.HasSplitMultiplicativeReduction R
    · rw [if_pos hs, if_pos (hsplit.mpr hs)]
    · rw [if_neg hs, if_neg (fun h => hs (hsplit.mp h))]
      by_cases hm : M₁.HasMultiplicativeReduction R
      · rw [if_pos hm, if_pos (hmult.mpr hm)]
      · rw [if_neg hm, if_neg (fun h => hm (hmult.mp h))]

end DVR


lemma LFunction_smul (E : WeierstrassCurve ℚ) [E.IsElliptic] (C : VariableChange ℚ) :
    (C • E).LFunction = E.LFunction := by
  unfold LFunction
  congr 1
  funext p
  unfold localEulerFactor localPowerSeries
  have hb : (C • E).baseChange (p.adicCompletion ℚ) =
      C.map (algebraMap ℚ (p.adicCompletion ℚ)) • E.baseChange (p.adicCompletion ℚ) :=
    (map_variableChange _ _ _).symm
  have hΔ : (E.baseChange (p.adicCompletion ℚ)).Δ ≠ 0 := by
    simp only [baseChange, map_Δ]
    exact (map_ne_zero _).mpr E.isUnit_Δ.ne_zero
  rw [hb, localPolynomial_smul _ _ _ hΔ]

end OMA.LInv

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1.H1 :=
  fun E _ C => OMA.LInv.LFunction_smul E C
