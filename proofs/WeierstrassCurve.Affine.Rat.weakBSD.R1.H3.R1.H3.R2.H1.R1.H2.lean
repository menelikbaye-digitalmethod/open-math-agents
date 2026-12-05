import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H1_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H1.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H1.R1
-- Credit: @ANaka

/-!
# Explicit 2-descent for elliptic curves with full 2-torsion

Over a number field `K`, given an elliptic curve `E` whose 2-division cubic splits over `K`,
an admissible change of variables puts `E` in the integral factored form
`y^2 = (x - e₁)(x - e₂)(x - e₃)` with pairwise distinct `e₁, e₂, e₃ ∈ 𝓞 K`.
Taking `S` to be the finite set of finite places dividing `(e₁ - e₂)(e₂ - e₃)(e₃ - e₁)`,
the classical 2-descent homomorphisms `(x - e₁, x - e₂)` land in `K(S, 2) × K(S, 2)` and
their joint kernel is contained in `2 E(K)` via the explicit halving formula.
-/

namespace OMA.ExplicitTwoDescent

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain NumberField Polynomial

section VariableChangeEquiv

variable {F : Type*} [Field F]

lemma vc_equation_iff (W : WeierstrassCurve F) (C : VariableChange F) (x y : F) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ↔
    (C • W).toAffine.Equation x y := by
  rw [WeierstrassCurve.Affine.equation_iff', WeierstrassCurve.Affine.equation_iff']
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hu6 : (C.u : F) ^ 6 ≠ 0 := pow_ne_zero 6 hu
  have hrel :
      (((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ^ 2 +
        W.a₁ * ((C.u : F) ^ 2 * x + C.r) * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) +
        W.a₃ * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) -
        (((C.u : F) ^ 2 * x + C.r) ^ 3 + W.a₂ * ((C.u : F) ^ 2 * x + C.r) ^ 2 +
          W.a₄ * ((C.u : F) ^ 2 * x + C.r) + W.a₆)) =
      (C.u : F) ^ 6 *
        (y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
          (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆)) := by
    simp only [variableChange_def, Units.val_inv_eq_inv_val]
    field_simp
    ring
  change _ = 0 ↔ _ = 0
  rw [hrel, mul_eq_zero, or_iff_right hu6]

lemma vc_nonsingular_iff (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) (x y : F) :
    W.toAffine.Nonsingular ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ↔
    (C • W).toAffine.Nonsingular x y := by
  have : (C • W).IsElliptic := inferInstance
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
      ← WeierstrassCurve.Affine.equation_iff_nonsingular]
  exact vc_equation_iff W C x y

lemma vc_negY (W : WeierstrassCurve F) (C : VariableChange F) (x y : F) :
    W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) =
    (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [WeierstrassCurve.Affine.negY, variableChange_def, Units.val_inv_eq_inv_val]
  change -((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) -
      W.a₁ * ((C.u : F) ^ 2 * x + C.r) - W.a₃ =
    (C.u : F) ^ 3 * (-y - (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x -
      (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t)) +
      (C.u : F) ^ 2 * C.s * x + C.t
  field_simp
  ring

lemma vc_slope [DecidableEq F] (W : WeierstrassCurve F) (C : VariableChange F) {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
      ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
      ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t) =
    (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy12 : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy
    subst hy12
    have hy' : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t ≠
        W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
          ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
      rw [vc_negY]
      intro heq
      apply hy
      have : (C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁) = 0 := by linear_combination heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hu))
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy',
        WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
    have hden : y₁ - (C • W).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hden_rel :
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) -
          W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
            ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) =
        (C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁) := by
      rw [vc_negY]; ring
    have hnum_rel :
        (3 * ((C.u : F) ^ 2 * x₁ + C.r) ^ 2 + 2 * W.a₂ * ((C.u : F) ^ 2 * x₁ + C.r) + W.a₄ -
          W.a₁ * ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)) =
        (C.u : F) ^ 4 * (3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) +
          C.s * ((C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁)) := by
      simp only [WeierstrassCurve.Affine.negY, variableChange_def, Units.val_inv_eq_inv_val]
      field_simp
      ring
    rw [hden_rel]
    change (3 * ((C.u : F) ^ 2 * x₁ + C.r) ^ 2 + 2 * W.a₂ * ((C.u : F) ^ 2 * x₁ + C.r) + W.a₄ -
          W.a₁ * ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)) / _ = _
    rw [hnum_rel]
    field_simp
  · have hx' : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      intro heq
      apply hx
      have : (C.u : F) ^ 2 * (x₁ - x₂) = 0 := by linear_combination heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hu))
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx', WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hsub' : ((C.u : F) ^ 2 * x₁ + C.r) - ((C.u : F) ^ 2 * x₂ + C.r) ≠ 0 := sub_ne_zero.mpr hx'
    field_simp
    ring

lemma vc_addX (W : WeierstrassCurve F) (C : VariableChange F) (x₁ x₂ ℓ : F) :
    W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
      ((C.u : F) * ℓ + C.s) =
    (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [WeierstrassCurve.Affine.addX, variableChange_def, Units.val_inv_eq_inv_val]
  change ((C.u : F) * ℓ + C.s) ^ 2 + W.a₁ * ((C.u : F) * ℓ + C.s) - W.a₂ -
      ((C.u : F) ^ 2 * x₁ + C.r) - ((C.u : F) ^ 2 * x₂ + C.r) =
    (C.u : F) ^ 2 * (ℓ ^ 2 + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * ℓ -
      (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - x₁ - x₂) + C.r
  field_simp
  ring

lemma vc_addY (W : WeierstrassCurve F) (C : VariableChange F) (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
      ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s) =
    (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ +
      (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY]
  rw [vc_addX]
  have hneg :
      ((C.u : F) * ℓ + C.s) * (((C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r) -
        ((C.u : F) ^ 2 * x₁ + C.r)) +
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) =
      (C.u : F) ^ 3 * (ℓ * ((C • W).toAffine.addX x₁ x₂ ℓ - x₁) + y₁) +
        (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by ring
  rw [hneg, vc_negY]

noncomputable def variableChangeAddEquiv [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    (C : VariableChange F) : (C • W).toAffine.Point ≃+ W.toAffine.Point where
  toFun P := match P with
    | 0 => 0
    | Point.some x y h =>
      Point.some ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
        ((vc_nonsingular_iff W C x y).mpr h)
  invFun Q := match Q with
    | 0 => 0
    | Point.some x y h =>
      Point.some ((C.u : F)⁻¹ ^ 2 * (x - C.r))
        ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t))
        ((vc_nonsingular_iff W C _ _).mp (by
          have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          have hx : (C.u : F) ^ 2 * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) + C.r = x := by
            field_simp; ring
          have hy : (C.u : F) ^ 3 * ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) +
              (C.u : F) ^ 2 * C.s * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) + C.t = y := by
            field_simp; ring
          rw [hx, hy]
          exact h))
  left_inv P := by
    cases P with
    | zero => rfl
    | some x y h =>
      have hu : (C.u : F) ≠ 0 := C.u.ne_zero
      simp only [Point.some.injEq]
      constructor <;> (field_simp; ring)
  right_inv Q := by
    cases Q with
    | zero => rfl
    | some x y h =>
      have hu : (C.u : F) ≠ 0 := C.u.ne_zero
      simp only [Point.some.injEq]
      constructor <;> (field_simp; ring)
  map_add' P Q := by
    cases P with
    | zero =>
      change _ = 0 + _
      rw [zero_add]; rfl
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        change _ = _ + 0
        rw [add_zero]; rfl
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
        · rw [Point.add_of_Y_eq hxy.1 hxy.2]
          have hx' : (C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r := by rw [hxy.1]
          have hy' : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t =
              W.toAffine.negY ((C.u : F) ^ 2 * x₂ + C.r)
                ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t) := by
            rw [vc_negY, hxy.1, hxy.2]
          exact (Point.add_of_Y_eq hx' hy').symm
        · have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          have hxy' : ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
              (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t =
                W.toAffine.negY ((C.u : F) ^ 2 * x₂ + C.r)
                  ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
            rintro ⟨hx', hy'⟩
            apply hxy
            have hx : x₁ = x₂ := by
              have : (C.u : F) ^ 2 * (x₁ - x₂) = 0 := by linear_combination hx'
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hu))
            refine ⟨hx, ?_⟩
            rw [vc_negY, hx] at hy'
            have : (C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x₂ y₂) = 0 := by
              linear_combination hy'
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hu))
          rw [Point.add_some hxy]
          dsimp only
          rw [Point.add_some hxy']
          simp only [Point.some.injEq]
          rw [vc_slope W C h₁.1 h₂.1 hxy]
          exact ⟨(vc_addX W C x₁ x₂ _).symm, (vc_addY W C x₁ x₂ y₁ _).symm⟩

def eqPointAddEquiv [DecidableEq F] {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) :
    W₁.toAffine.Point ≃+ W₂.toAffine.Point := by
  subst h
  exact AddEquiv.refl _

end VariableChangeEquiv

section QuotientSquares

variable {K : Type*} [Field K]

abbrev SquareQuot (K : Type*) [Field K] :=
  Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range

lemma sq_mk_eq_one (u : Kˣ) : (QuotientGroup.mk (u ^ 2) : SquareQuot K) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩

lemma mul_self_eq_one_sq (z : SquareQuot K) : z * z = 1 := by
  induction z using QuotientGroup.induction_on with
  | H u =>
    rw [← QuotientGroup.mk_mul, ← sq]
    exact sq_mk_eq_one u

lemma sq_mul_one (x : SquareQuot K) : x * 1 = x := by
  induction x using QuotientGroup.induction_on with
  | H u =>
    change QuotientGroup.mk u * QuotientGroup.mk 1 = QuotientGroup.mk u
    rw [← QuotientGroup.mk_mul, mul_one]

lemma sq_one_mul (x : SquareQuot K) : 1 * x = x := by
  induction x using QuotientGroup.induction_on with
  | H u =>
    change QuotientGroup.mk 1 * QuotientGroup.mk u = QuotientGroup.mk u
    rw [← QuotientGroup.mk_mul, one_mul]

lemma sq_mul_comm (x y : SquareQuot K) : x * y = y * x := by
  induction x using QuotientGroup.induction_on with
  | H u =>
    induction y using QuotientGroup.induction_on with
    | H v =>
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mul_comm]

lemma eq_of_mul_eq_one_sq {x y : SquareQuot K} (h : x * y = 1) : x = y := by
  have hy : y * y = 1 := mul_self_eq_one_sq y
  have h1 : x * (y * y) = (x * y) * y := (mul_assoc x y y).symm
  rw [hy, sq_mul_one, h, sq_one_mul] at h1
  exact h1

lemma mk_eq_one_iff_sq (u : Kˣ) :
    (QuotientGroup.mk u : SquareQuot K) = 1 ↔ ∃ s : K, s ^ 2 = (u : K) := by
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(w : K), ?_⟩
    have := congrArg Units.val hw
    simpa [powMonoidHom_apply] using this
  · rintro ⟨s, hs⟩
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hs
      exact u.ne_zero hs.symm
    refine ⟨Units.mk0 s hs0, ?_⟩
    ext
    simpa [powMonoidHom_apply] using hs

end QuotientSquares

section FactoredCurve

variable {K : Type*} [Field K]

def factoredCurve (e₁ e₂ e₃ : K) : WeierstrassCurve.Affine K :=
  ⟨0, -(e₁ + e₂ + e₃), 0, e₁ * e₂ + e₂ * e₃ + e₃ * e₁, -(e₁ * e₂ * e₃)⟩

lemma factoredCurve_equation_iff (e₁ e₂ e₃ x y : K) :
    (factoredCurve e₁ e₂ e₃).Equation x y ↔
      y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [factoredCurve]
  constructor <;> (intro h; linear_combination h)

lemma factoredCurve_negY (e₁ e₂ e₃ x y : K) :
    (factoredCurve e₁ e₂ e₃).negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, factoredCurve]

lemma factoredCurve_Δ (e₁ e₂ e₃ : K) :
    (factoredCurve e₁ e₂ e₃).Δ = 16 * (e₁ - e₂) ^ 2 * (e₂ - e₃) ^ 2 * (e₃ - e₁) ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, factoredCurve]
  ring

lemma factoredCurve_comm23 (e₁ e₂ e₃ : K) :
    factoredCurve e₁ e₂ e₃ = factoredCurve e₁ e₃ e₂ := by
  ext <;> simp only [factoredCurve] <;> ring

lemma factoredCurve_swap12 (e₁ e₂ e₃ : K) :
    factoredCurve e₁ e₂ e₃ = factoredCurve e₂ e₁ e₃ := by
  ext <;> simp only [factoredCurve] <;> ring

variable [DecidableEq K]

/-- The 2-descent map `φ` associated to the root `e` of a factored curve `y² = (x - e)(x - a)(x - b)`. -/
noncomputable def descentFun {e a b : K} (hea : e ≠ a) (heb : e ≠ b)
    (P : (factoredCurve e a b).Point) : SquareQuot K :=
  match P with
  | 0 => 1
  | Point.some x _ _ =>
    if hx : x = e then
      QuotientGroup.mk (Units.mk0 ((e - a) * (e - b)) (mul_ne_zero (sub_ne_zero.mpr hea) (sub_ne_zero.mpr heb)))
    else
      QuotientGroup.mk (Units.mk0 (x - e) (sub_ne_zero.mpr hx))

lemma descentFun_zero {e a b : K} (hea : e ≠ a) (heb : e ≠ b) :
    descentFun hea heb (0 : (factoredCurve e a b).Point) = 1 := rfl

lemma descentFun_neg {e a b : K} (hea : e ≠ a) (heb : e ≠ b)
    (P : (factoredCurve e a b).Point) :
    descentFun hea heb (-P) = descentFun hea heb P := by
  cases P with
  | zero => rfl
  | some x y h =>
    change descentFun hea heb (Point.some x _ _) = descentFun hea heb (Point.some x y h)
    rfl

lemma descentFun_some_eq {e a b : K} (hea : e ≠ a) (heb : e ≠ b)
    {y : K} (h : (factoredCurve e a b).Nonsingular e y) :
    descentFun hea heb (Point.some e y h) =
      QuotientGroup.mk (Units.mk0 ((e - a) * (e - b))
        (mul_ne_zero (sub_ne_zero.mpr hea) (sub_ne_zero.mpr heb))) := by
  simp [descentFun]

lemma descentFun_some_ne {e a b : K} (hea : e ≠ a) (heb : e ≠ b)
    {x y : K} (h : (factoredCurve e a b).Nonsingular x y) (hx : x ≠ e) :
    descentFun hea heb (Point.some x y h) =
      QuotientGroup.mk (Units.mk0 (x - e) (sub_ne_zero.mpr hx)) := by
  simp [descentFun, hx]

lemma addX_sub_root_of_eq {e a b : K}
    {x₂ y₁ y₂ : K} (h₁ : (factoredCurve e a b).Equation e y₁)
    (h₂ : (factoredCurve e a b).Equation x₂ y₂) (hx₂ : x₂ ≠ e) :
    ((factoredCurve e a b).addX e x₂ ((factoredCurve e a b).slope e x₂ y₁ y₂) - e) * (x₂ - e) =
      (e - a) * (e - b) := by
  have hy₁0 : y₁ = 0 := by
    have := (factoredCurve_equation_iff e a b e y₁).mp h₁
    simp only [sub_self, zero_mul] at this
    exact sq_eq_zero_iff.mp this
  have hy₂ : y₂ ^ 2 = (x₂ - e) * (x₂ - a) * (x₂ - b) :=
    (factoredCurve_equation_iff e a b x₂ y₂).mp h₂
  have hne : e ≠ x₂ := hx₂.symm
  rw [WeierstrassCurve.Affine.slope_of_X_ne hne, hy₁0]
  simp only [WeierstrassCurve.Affine.addX, factoredCurve, zero_sub, zero_mul, add_zero, sub_neg_eq_add]
  have hsub1 : e - x₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsub2 : x₂ - e ≠ 0 := sub_ne_zero.mpr hx₂
  have hsq : (-y₂ / (e - x₂)) ^ 2 = (x₂ - a) * (x₂ - b) / (x₂ - e) := by
    rw [div_pow, neg_sq, hy₂]
    field_simp
    ring
  rw [hsq]
  field_simp
  ring

lemma add_eval_at_root {e a b : K} {x₁ x₂ y₁ y₂ : K}
    (h₁ : (factoredCurve e a b).Equation x₁ y₁)
    (h₂ : (factoredCurve e a b).Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (factoredCurve e a b).negY x₂ y₂)) :
    (x₁ - e) * (x₂ - e) *
      ((factoredCurve e a b).addX x₁ x₂ ((factoredCurve e a b).slope x₁ x₂ y₁ y₂) - e) =
    ((factoredCurve e a b).slope x₁ x₂ y₁ y₂ * (e - x₁) + y₁) ^ 2 := by
  set ℓ := (factoredCurve e a b).slope x₁ x₂ y₁ y₂
  set x₃ := (factoredCurve e a b).addX x₁ x₂ ℓ
  have hpoly := (factoredCurve e a b).addPolynomial_slope h₁ h₂ hxy
  have heval := congrArg (Polynomial.eval e) hpoly
  have hlhs : ((factoredCurve e a b).addPolynomial x₁ y₁ ℓ).eval e = (ℓ * (e - x₁) + y₁) ^ 2 := by
    simp only [WeierstrassCurve.Affine.addPolynomial, WeierstrassCurve.Affine.polynomial,
      WeierstrassCurve.Affine.linePolynomial, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      factoredCurve]
    ring
  have hrhs : (-((X - C x₁) * (X - C x₂) * (X - C x₃))).eval e =
      (x₁ - e) * (x₂ - e) * (x₃ - e) := by
    simp only [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    ring
  rw [hlhs, hrhs] at heval
  exact heval.symm

lemma descentFun_add_left_root {e a b : K} (hea : e ≠ a) (heb : e ≠ b)
    {y₁ x₂ y₂ : K} (h₁ : (factoredCurve e a b).Nonsingular e y₁)
    (h₂ : (factoredCurve e a b).Nonsingular x₂ y₂) (hx₂ : x₂ ≠ e) :
    descentFun hea heb (Point.some e y₁ h₁ + Point.some x₂ y₂ h₂) =
      descentFun hea heb (Point.some e y₁ h₁) * descentFun hea heb (Point.some x₂ y₂ h₂) := by
  have hxy : ¬(e = x₂ ∧ y₁ = (factoredCurve e a b).negY x₂ y₂) := fun h => hx₂ h.1.symm
  rw [Point.add_some hxy]
  set x₃ := (factoredCurve e a b).addX e x₂ ((factoredCurve e a b).slope e x₂ y₁ y₂)
  have hprod : (x₃ - e) * (x₂ - e) = (e - a) * (e - b) :=
    addX_sub_root_of_eq h₁.1 h₂.1 hx₂
  have hprod_ne : (e - a) * (e - b) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hea) (sub_ne_zero.mpr heb)
  have hx₃ : x₃ ≠ e := by
    intro h0
    rw [h0, sub_self, zero_mul] at hprod
    exact hprod_ne hprod.symm
  rw [descentFun_some_ne hea heb _ hx₃, descentFun_some_eq hea heb h₁,
      descentFun_some_ne hea heb h₂ hx₂]
  apply eq_of_mul_eq_one_sq
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  have hu : Units.mk0 (x₃ - e) (sub_ne_zero.mpr hx₃) *
      (Units.mk0 ((e - a) * (e - b)) hprod_ne * Units.mk0 (x₂ - e) (sub_ne_zero.mpr hx₂)) =
      (Units.mk0 ((e - a) * (e - b)) hprod_ne) ^ 2 := by
    ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
    linear_combination ((e - a) * (e - b)) * hprod
  rw [hu]
  exact sq_mk_eq_one _

lemma descentFun_add {e a b : K} (hea : e ≠ a) (heb : e ≠ b)
    (P Q : (factoredCurve e a b).Point) :
    descentFun hea heb (P + Q) = descentFun hea heb P * descentFun hea heb Q := by
  cases P with
  | zero =>
    change descentFun hea heb (0 + Q) = descentFun hea heb 0 * descentFun hea heb Q
    rw [zero_add, descentFun_zero]
    exact (sq_one_mul _).symm
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change descentFun hea heb (Point.some x₁ y₁ h₁ + 0) =
        descentFun hea heb (Point.some x₁ y₁ h₁) * descentFun hea heb 0
      rw [add_zero, descentFun_zero]
      exact (sq_mul_one _).symm
    | some x₂ y₂ h₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = (factoredCurve e a b).negY x₂ y₂
      · obtain ⟨hx12, hy12⟩ := hxy
        rw [Point.add_of_Y_eq hx12 hy12, descentFun_zero]
        have hsame : descentFun hea heb (Point.some x₁ y₁ h₁) =
            descentFun hea heb (Point.some x₂ y₂ h₂) := by
          subst hx12
          rfl
        rw [hsame, mul_self_eq_one_sq]
      · by_cases hx₁ : x₁ = e
        · subst x₁
          have hx₂ : x₂ ≠ e := by
            intro hx₂
            subst x₂
            apply hxy
            refine ⟨rfl, ?_⟩
            have hy₁0 : y₁ = 0 := by
              have := (factoredCurve_equation_iff e a b e y₁).mp h₁.1
              simp only [sub_self, zero_mul] at this
              exact sq_eq_zero_iff.mp this
            have hy₂0 : y₂ = 0 := by
              have := (factoredCurve_equation_iff e a b e y₂).mp h₂.1
              simp only [sub_self, zero_mul] at this
              exact sq_eq_zero_iff.mp this
            rw [factoredCurve_negY, hy₁0, hy₂0, neg_zero]
          exact descentFun_add_left_root hea heb h₁ h₂ hx₂
        · by_cases hx₂ : x₂ = e
          · subst x₂
            rw [add_comm]
            have h := descentFun_add_left_root hea heb h₂ h₁ hx₁
            exact h.trans (sq_mul_comm _ _)
          · rw [Point.add_some hxy]
            set ℓ := (factoredCurve e a b).slope x₁ x₂ y₁ y₂
            set x₃ := (factoredCurve e a b).addX x₁ x₂ ℓ
            by_cases hx₃ : x₃ = e
            · set R : (factoredCurve e a b).Point := Point.some x₃ _ (nonsingular_add h₁ h₂ hxy)
              have hPeq : Point.some x₁ y₁ h₁ = R + (-Point.some x₂ y₂ h₂) := by
                have hsum : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = R := Point.add_some hxy
                rw [← hsum]
                abel
              have hR_add : descentFun hea heb (R + (-Point.some x₂ y₂ h₂)) =
                  descentFun hea heb R * descentFun hea heb (-Point.some x₂ y₂ h₂) := by
                have hR' : ∀ (x' y' : K) (hx' : x' = e) (h' : (factoredCurve e a b).Nonsingular x' y'),
                    descentFun hea heb (Point.some x' y' h' + (-Point.some x₂ y₂ h₂)) =
                    descentFun hea heb (Point.some x' y' h') *
                      descentFun hea heb (-Point.some x₂ y₂ h₂) := by
                  intro x' y' hx' h'
                  subst x'
                  exact descentFun_add_left_root hea heb h' _ hx₂
                exact hR' x₃ _ hx₃ (nonsingular_add h₁ h₂ hxy)
              rw [← hPeq, descentFun_neg] at hR_add
              have hmul : descentFun hea heb (Point.some x₁ y₁ h₁) * descentFun hea heb (Point.some x₂ y₂ h₂) =
                  descentFun hea heb R := by
                rw [hR_add, mul_assoc, mul_self_eq_one_sq]
                exact sq_mul_one _
              exact hmul.symm
            · rw [descentFun_some_ne hea heb _ hx₃,
                  descentFun_some_ne hea heb h₁ hx₁,
                  descentFun_some_ne hea heb h₂ hx₂]
              have hval := add_eval_at_root h₁.1 h₂.1 hxy
              have hne_lhs : (x₁ - e) * (x₂ - e) * (x₃ - e) ≠ 0 :=
                mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx₁) (sub_ne_zero.mpr hx₂)) (sub_ne_zero.mpr hx₃)
              have hμ_ne : ℓ * (e - x₁) + y₁ ≠ 0 := by
                intro h0
                rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hval
                exact hne_lhs hval
              apply eq_of_mul_eq_one_sq
              rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
              have hu : Units.mk0 (x₃ - e) (sub_ne_zero.mpr hx₃) *
                  (Units.mk0 (x₁ - e) (sub_ne_zero.mpr hx₁) *
                    Units.mk0 (x₂ - e) (sub_ne_zero.mpr hx₂)) =
                  (Units.mk0 (ℓ * (e - x₁) + y₁) hμ_ne) ^ 2 := by
                ext
                simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
                linear_combination hval
              rw [hu]
              exact sq_mk_eq_one _

/-- Explicit halving on `factoredCurve e₁ e₂ e₃`: if `x - eᵢ = uᵢ²` with `u₁ u₂ u₃ = y`,
then `Q = (x + u₁u₂ + u₂u₃ + u₃u₁, (u₁ + u₂)(u₂ + u₃)(u₃ + u₁))` satisfies `2 • Q = (x, y)`. -/
lemma exists_half_of_squares [CharZero K] {e₁ e₂ e₃ : K}
    [(factoredCurve e₁ e₂ e₃).IsElliptic]
    (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h31 : e₃ ≠ e₁)
    {x y : K} (hP : (factoredCurve e₁ e₂ e₃).Nonsingular x y)
    (u₁ u₂ u₃ : K) (hu₁ : u₁ ^ 2 = x - e₁) (hu₂ : u₂ ^ 2 = x - e₂)
    (hu₃ : u₃ ^ 2 = x - e₃) (hy : u₁ * u₂ * u₃ = y) :
    ∃ Q : (factoredCurve e₁ e₂ e₃).Point, (2 : ℕ) • Q = Point.some x y hP := by
  have he₁ : e₁ = x - u₁ ^ 2 := by linear_combination hu₁
  have he₂ : e₂ = x - u₂ ^ 2 := by linear_combination hu₂
  have he₃ : e₃ = x - u₃ ^ 2 := by linear_combination hu₃
  have hsum12 : u₁ + u₂ ≠ 0 := by
    intro h0
    have hsq : u₁ ^ 2 = u₂ ^ 2 := by linear_combination (u₁ - u₂) * h0
    apply h12
    rw [he₁, he₂, hsq]
  have hsum23 : u₂ + u₃ ≠ 0 := by
    intro h0
    have hsq : u₂ ^ 2 = u₃ ^ 2 := by linear_combination (u₂ - u₃) * h0
    apply h23
    rw [he₂, he₃, hsq]
  have hsum31 : u₃ + u₁ ≠ 0 := by
    intro h0
    have hsq : u₃ ^ 2 = u₁ ^ 2 := by linear_combination (u₃ - u₁) * h0
    apply h31
    rw [he₃, he₁, hsq]
  let xQ : K := x + u₁ * u₂ + u₂ * u₃ + u₃ * u₁
  let yQ : K := (u₁ + u₂) * (u₂ + u₃) * (u₃ + u₁)
  have hyQ_ne : yQ ≠ 0 := mul_ne_zero (mul_ne_zero hsum12 hsum23) hsum31
  have hQ_eq : (factoredCurve e₁ e₂ e₃).Equation xQ yQ := by
    rw [factoredCurve_equation_iff]
    dsimp only [xQ, yQ]
    rw [he₁, he₂, he₃]
    ring
  have hQ_ns : (factoredCurve e₁ e₂ e₃).Nonsingular xQ yQ :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp hQ_eq
  refine ⟨Point.some xQ yQ hQ_ns, ?_⟩
  rw [two_nsmul]
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have hyQ_neg : yQ ≠ (factoredCurve e₁ e₂ e₃).negY xQ yQ := by
    rw [factoredCurve_negY]
    intro heq
    have : (2 : K) * yQ = 0 := by linear_combination heq
    exact hyQ_ne ((mul_eq_zero.mp this).resolve_left h2ne)
  rw [Point.add_of_Y_ne hyQ_neg]
  simp only [Point.some.injEq]
  have hslope : (factoredCurve e₁ e₂ e₃).slope xQ xQ yQ yQ = u₁ + u₂ + u₃ := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyQ_neg, factoredCurve_negY]
    have hden : yQ - -yQ = 2 * yQ := by ring
    have hden_ne : (2 : K) * yQ ≠ 0 := mul_ne_zero h2ne hyQ_ne
    rw [hden]
    simp only [factoredCurve]
    dsimp only [xQ, yQ]
    rw [he₁, he₂, he₃]
    rw [div_eq_iff hden_ne]
    ring
  have hx_eq : (factoredCurve e₁ e₂ e₃).addX xQ xQ ((factoredCurve e₁ e₂ e₃).slope xQ xQ yQ yQ) = x := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addX, factoredCurve]
    dsimp only [xQ]
    rw [he₁, he₂, he₃]
    ring
  have hy_eq : (factoredCurve e₁ e₂ e₃).addY xQ xQ yQ ((factoredCurve e₁ e₂ e₃).slope xQ xQ yQ yQ) = y := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hx_eq, hslope,
        factoredCurve_negY]
    dsimp only [xQ, yQ]
    rw [← hy]
    ring
  exact ⟨hx_eq, hy_eq⟩

lemma kernel_subset_two_mul [CharZero K] {e₁ e₂ e₃ : K}
    [(factoredCurve e₁ e₂ e₃).IsElliptic]
    (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h31 : e₃ ≠ e₁)
    (P : (factoredCurve e₁ e₂ e₃).Point)
    (hφ₁ : descentFun h12 h31.symm P = 1)
    (hφ₂ : descentFun h12.symm h23 (eqPointAddEquiv (factoredCurve_swap12 e₁ e₂ e₃) P) = 1) :
    ∃ Q : (factoredCurve e₁ e₂ e₃).Point, (2 : ℕ) • Q = P := by
  cases P with
  | zero => exact ⟨0, nsmul_zero 2⟩
  | some x y hP =>
    have hEq : y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) :=
      (factoredCurve_equation_iff e₁ e₂ e₃ x y).mp hP.1
    have hP2_ns : (factoredCurve e₂ e₁ e₃).Nonsingular x y := by
      rw [← factoredCurve_swap12 e₁ e₂ e₃]
      exact hP
    have hP2_eq : eqPointAddEquiv (factoredCurve_swap12 e₁ e₂ e₃) (Point.some x y hP) =
        Point.some x y hP2_ns := by
      have hgen : ∀ {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂)
          (ha : W₁.toAffine.Nonsingular x y) (hb : W₂.toAffine.Nonsingular x y),
          eqPointAddEquiv h (Point.some x y ha) = Point.some x y hb := by
        intro W₁ W₂ h ha hb; subst h; rfl
      exact hgen (factoredCurve_swap12 e₁ e₂ e₃) hP hP2_ns
    rw [hP2_eq] at hφ₂
    have hroots : ∃ u₁ u₂ u₃ : K,
        u₁ ^ 2 = x - e₁ ∧ u₂ ^ 2 = x - e₂ ∧ u₃ ^ 2 = x - e₃ ∧ u₁ * u₂ * u₃ = y := by
      by_cases hx₁ : x = e₁
      · subst x
        have hy0 : y = 0 := by
          simp only [sub_self, zero_mul] at hEq
          exact sq_eq_zero_iff.mp hEq
        rw [descentFun_some_eq h12 h31.symm hP, mk_eq_one_iff_sq] at hφ₁
        rw [descentFun_some_ne h12.symm h23 hP2_ns h12, mk_eq_one_iff_sq] at hφ₂
        obtain ⟨s₁, hs₁⟩ := hφ₁
        obtain ⟨u₂, hu₂⟩ := hφ₂
        have hu₂_ne : u₂ ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hu₂
          exact h12 (sub_eq_zero.mp hu₂.symm)
        refine ⟨0, u₂, s₁ / u₂, by ring, by simpa only [Units.val_mk0] using hu₂, ?_, by rw [hy0]; ring⟩
        rw [div_pow, hs₁, hu₂]
        simp only [Units.val_mk0]
        have hsub : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr h12
        field_simp
      · by_cases hx₂ : x = e₂
        · subst x
          have hy0 : y = 0 := by
            simp only [sub_self, mul_zero, zero_mul] at hEq
            exact sq_eq_zero_iff.mp hEq
          rw [descentFun_some_ne h12 h31.symm hP hx₁, mk_eq_one_iff_sq] at hφ₁
          rw [descentFun_some_eq h12.symm h23 hP2_ns, mk_eq_one_iff_sq] at hφ₂
          obtain ⟨u₁, hu₁⟩ := hφ₁
          obtain ⟨s₂, hs₂⟩ := hφ₂
          have hu₁_ne : u₁ ≠ 0 := by
            intro h0
            rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hu₁
            exact hx₁ (sub_eq_zero.mp hu₁.symm)
          refine ⟨u₁, 0, s₂ / u₁, by simpa only [Units.val_mk0] using hu₁, by ring, ?_, by rw [hy0]; ring⟩
          rw [div_pow, hs₂, hu₁]
          simp only [Units.val_mk0]
          have hsub : e₂ - e₁ ≠ 0 := sub_ne_zero.mpr h12.symm
          field_simp
        · rw [descentFun_some_ne h12 h31.symm hP hx₁, mk_eq_one_iff_sq] at hφ₁
          rw [descentFun_some_ne h12.symm h23 hP2_ns hx₂, mk_eq_one_iff_sq] at hφ₂
          obtain ⟨u₁, hu₁⟩ := hφ₁
          obtain ⟨u₂, hu₂⟩ := hφ₂
          have hu₁_ne : u₁ ≠ 0 := by
            intro h0
            rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hu₁
            exact hx₁ (sub_eq_zero.mp hu₁.symm)
          have hu₂_ne : u₂ ≠ 0 := by
            intro h0
            rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hu₂
            exact hx₂ (sub_eq_zero.mp hu₂.symm)
          have hu12_ne : u₁ * u₂ ≠ 0 := mul_ne_zero hu₁_ne hu₂_ne
          refine ⟨u₁, u₂, y / (u₁ * u₂),
            by simpa only [Units.val_mk0] using hu₁,
            by simpa only [Units.val_mk0] using hu₂, ?_, by field_simp⟩
          rw [div_pow, mul_pow, hu₁, hu₂, hEq]
          simp only [Units.val_mk0]
          have hsub1 : x - e₁ ≠ 0 := sub_ne_zero.mpr hx₁
          have hsub2 : x - e₂ ≠ 0 := sub_ne_zero.mpr hx₂
          field_simp
    obtain ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, hy⟩ := hroots
    exact exists_half_of_squares h12 h23 h31 hP u₁ u₂ u₃ hu₁ hu₂ hu₃ hy

end FactoredCurve

section SelmerMembership

lemma valuationOfNeZeroMod_two_eq_one_of_sq {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) (u w : Kˣ)
    (h : v.valuation K u = (v.valuation K w) ^ 2) :
    v.valuationOfNeZeroMod 2 (QuotientGroup.mk u) = 1 := by
  have hval : v.valuationOfNeZero u = v.valuationOfNeZero (w ^ 2) := by
    rw [← WithZero.coe_inj, v.valuationOfNeZero_eq, v.valuationOfNeZero_eq,
        Units.val_pow_eq_pow_val, map_pow]
    exact h
  have h1 : (QuotientGroup.mk (w ^ 2) : SquareQuot K) = 1 := sq_mk_eq_one w
  have h2 : v.valuationOfNeZeroMod 2 (QuotientGroup.mk (w ^ 2)) = 1 := by
    rw [h1, map_one]
  rw [← h2]
  dsimp only [HeightOneSpectrum.valuationOfNeZeroMod, MonoidHom.comp_apply]
  apply congrArg (Int.quotientZMultiplesNatEquivZMod 2).toMultiplicative.toMonoidHom
  change QuotientGroup.map (powMonoidHom 2 : Kˣ →* Kˣ).range
      (AddSubgroup.toSubgroup (AddSubgroup.zmultiples (2 : ℤ))) v.valuationOfNeZero _
      (QuotientGroup.mk' (powMonoidHom 2 : Kˣ →* Kˣ).range u) =
    QuotientGroup.map (powMonoidHom 2 : Kˣ →* Kˣ).range
      (AddSubgroup.toSubgroup (AddSubgroup.zmultiples (2 : ℤ))) v.valuationOfNeZero _
      (QuotientGroup.mk' (powMonoidHom 2 : Kˣ →* Kˣ).range (w ^ 2))
  rw [QuotientGroup.map_mk', QuotientGroup.map_mk', hval]

lemma valuation_factor_eq_one {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) {x y : R}
    (hxy : v.valuation K (algebraMap R K (x * y)) = 1) :
    v.valuation K (algebraMap R K x) = 1 := by
  have hx : v.valuation K (algebraMap R K x) ≤ 1 := v.valuation_le_one x
  have hy : v.valuation K (algebraMap R K y) ≤ 1 := v.valuation_le_one y
  rw [map_mul, map_mul] at hxy
  by_contra hne
  have hlt : v.valuation K (algebraMap R K x) < 1 := lt_of_le_of_ne hx hne
  have hprod_lt : v.valuation K (algebraMap R K x) * v.valuation K (algebraMap R K y) < 1 := by
    calc v.valuation K (algebraMap R K x) * v.valuation K (algebraMap R K y)
        ≤ v.valuation K (algebraMap R K x) * 1 := by gcongr
      _ = v.valuation K (algebraMap R K x) := mul_one _
      _ < 1 := hlt
  exact (ne_of_lt hprod_lt) hxy

lemma descentFun_mem_selmerGroup {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [DecidableEq K] [Algebra R K] [IsFractionRing R K]
    {e a b : R}
    (hea : algebraMap R K e ≠ algebraMap R K a)
    (heb : algebraMap R K e ≠ algebraMap R K b)
    (S : Set (HeightOneSpectrum R))
    (hS_ea : ∀ v ∉ S, v.valuation K (algebraMap R K (e - a)) = 1)
    (hS_eb : ∀ v ∉ S, v.valuation K (algebraMap R K (e - b)) = 1)
    (P : (factoredCurve (algebraMap R K e) (algebraMap R K a) (algebraMap R K b)).Point) :
    descentFun hea heb P ∈ selmerGroup (R := R) (K := K) (S := S) (n := 2) := by
  intro v hv
  cases P with
  | zero =>
    change v.valuationOfNeZeroMod 2 (descentFun hea heb 0) = 1
    rw [descentFun_zero, map_one]
  | some x y hP =>
    have hvea : v.valuation K (algebraMap R K e - algebraMap R K a) = 1 := by
      rw [← map_sub]; exact hS_ea v hv
    have hveb : v.valuation K (algebraMap R K e - algebraMap R K b) = 1 := by
      rw [← map_sub]; exact hS_eb v hv
    by_cases hxe : x = algebraMap R K e
    · subst hxe
      rw [descentFun_some_eq hea heb hP]
      refine valuationOfNeZeroMod_two_eq_one_of_sq v _ 1 ?_
      simp only [Units.val_mk0, Units.val_one, map_one, one_pow, map_mul, hvea, hveb, mul_one]
    · rw [descentFun_some_ne hea heb hP hxe]
      have hEq : y ^ 2 = (x - algebraMap R K e) * (x - algebraMap R K a) * (x - algebraMap R K b) :=
        (factoredCurve_equation_iff _ _ _ x y).mp hP.1
      have hve : v.valuation K (algebraMap R K e) ≤ 1 := v.valuation_le_one e
      have hva : v.valuation K (algebraMap R K a) ≤ 1 := v.valuation_le_one a
      have hvb : v.valuation K (algebraMap R K b) ≤ 1 := v.valuation_le_one b
      by_cases hgt : 1 < v.valuation K x
      · have hvxe : v.valuation K (x - algebraMap R K e) = v.valuation K x :=
          (v.valuation K).map_sub_eq_of_lt_left (lt_of_le_of_lt hve hgt)
        have hvxa : v.valuation K (x - algebraMap R K a) = v.valuation K x :=
          (v.valuation K).map_sub_eq_of_lt_left (lt_of_le_of_lt hva hgt)
        have hvxb : v.valuation K (x - algebraMap R K b) = v.valuation K x :=
          (v.valuation K).map_sub_eq_of_lt_left (lt_of_le_of_lt hvb hgt)
        have hvy2 : (v.valuation K y) ^ 2 = (v.valuation K x) ^ 3 := by
          rw [← map_pow, hEq, map_mul, map_mul, hvxe, hvxa, hvxb, pow_succ, pow_two]
        have hx0 : x ≠ 0 := by
          intro h0
          rw [h0, map_zero] at hgt
          exact not_lt_of_ge (zero_le_one' (WithZero (Multiplicative ℤ))) hgt
        have hy0 : y ≠ 0 := by
          intro h0
          rw [h0, map_zero, zero_pow (by norm_num : 2 ≠ 0)] at hvy2
          have hx_pos : (0 : WithZero (Multiplicative ℤ)) < v.valuation K x :=
            lt_trans (zero_lt_one' _) hgt
          have : (0 : WithZero (Multiplicative ℤ)) < (v.valuation K x) ^ 3 := pow_pos hx_pos 3
          exact (ne_of_lt this) hvy2
        refine valuationOfNeZeroMod_two_eq_one_of_sq v _ (Units.mk0 (y / x) (div_ne_zero hy0 hx0)) ?_
        simp only [Units.val_mk0, map_div₀, div_pow, hvxe]
        rw [hvy2]
        have hvx0 : v.valuation K x ≠ 0 := (v.valuation K).ne_zero_iff.mpr hx0
        have hvx20 : (v.valuation K x) ^ 2 ≠ 0 := pow_ne_zero 2 hvx0
        rw [eq_div_iff hvx20, ← pow_succ']
      · have hvx_le : v.valuation K x ≤ 1 := le_of_not_gt hgt
        have hvxe_le : v.valuation K (x - algebraMap R K e) ≤ 1 :=
          (v.valuation K).map_sub_le hvx_le hve
        by_cases hvxe1 : v.valuation K (x - algebraMap R K e) = 1
        · refine valuationOfNeZeroMod_two_eq_one_of_sq v _ 1 ?_
          simp only [Units.val_mk0, Units.val_one, map_one, one_pow, hvxe1]
        · have hvxe_lt : v.valuation K (x - algebraMap R K e) < 1 := lt_of_le_of_ne hvxe_le hvxe1
          have hvxa1 : v.valuation K (x - algebraMap R K a) = 1 := by
            have hdecomp : x - algebraMap R K a =
                (x - algebraMap R K e) + (algebraMap R K e - algebraMap R K a) := by ring
            rw [hdecomp, (v.valuation K).map_add_eq_of_lt_right (by rw [hvea]; exact hvxe_lt), hvea]
          have hvxb1 : v.valuation K (x - algebraMap R K b) = 1 := by
            have hdecomp : x - algebraMap R K b =
                (x - algebraMap R K e) + (algebraMap R K e - algebraMap R K b) := by ring
            rw [hdecomp, (v.valuation K).map_add_eq_of_lt_right (by rw [hveb]; exact hvxe_lt), hveb]
          have hvy2 : (v.valuation K y) ^ 2 = v.valuation K (x - algebraMap R K e) := by
            rw [← map_pow, hEq, map_mul, map_mul, hvxa1, hvxb1, mul_one, mul_one]
          have hy0 : y ≠ 0 := by
            intro h0
            rw [h0, map_zero, zero_pow (by norm_num : 2 ≠ 0)] at hvy2
            have hne0 : v.valuation K (x - algebraMap R K e) ≠ 0 :=
              (v.valuation K).ne_zero_iff.mpr (sub_ne_zero.mpr hxe)
            exact hne0 hvy2.symm
          refine valuationOfNeZeroMod_two_eq_one_of_sq v _ (Units.mk0 y hy0) ?_
          simp only [Units.val_mk0, hvy2]

end SelmerMembership

section ReductionToFactored

lemma multiset_card_eq_three {α : Type*} {s : Multiset α} (hs : s.card = 3) :
    ∃ r₁ r₂ r₃ : α, s = {r₁, r₂, r₃} := by
  induction s using Quotient.inductionOn with
  | h l =>
    match l with
    | [r₁, r₂, r₃] => exact ⟨r₁, r₂, r₃, rfl⟩
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hs

lemma exists_factored_variableChange {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (hs : E.twoTorsionPolynomial.toPoly.Splits) :
    ∃ (e₁ e₂ e₃ : 𝓞 K) (C : VariableChange K),
      C • (E : WeierstrassCurve K) =
        factoredCurve (algebraMap (𝓞 K) K e₁) (algebraMap (𝓞 K) K e₂)
          (algebraMap (𝓞 K) K e₃) := by
  let p : K[X] := E.twoTorsionPolynomial.toPoly
  have hp_def : p = C 4 * X ^ 3 + C E.b₂ * X ^ 2 + C (2 * E.b₄) * X + C E.b₆ := by
    simp [p, WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly]
  have h4 : (4 : K) ≠ 0 := by norm_num
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hdeg : p.natDegree = 3 := by
    rw [hp_def]
    compute_degree!
  have hlc : p.leadingCoeff = 4 := by
    rw [Polynomial.leadingCoeff, hdeg, hp_def]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hcard : p.roots.card = 3 := by
    rw [← hs.natDegree_eq_card_roots, hdeg]
  obtain ⟨r₁, r₂, r₃, hroots⟩ := multiset_card_eq_three hcard
  have hprod : p = C 4 * ((X - C r₁) * (X - C r₂) * (X - C r₃)) := by
    have h := hs.eq_prod_roots
    rw [hlc, hroots] at h
    simpa [Multiset.map_cons, Multiset.prod_cons, mul_assoc] using h
  have hb₂ : E.b₂ = -4 * (r₁ + r₂ + r₃) := by
    have h := congrArg (fun q : K[X] => q.coeff 2) (hp_def.symm.trans hprod)
    have hL : (C 4 * X ^ 3 + C E.b₂ * X ^ 2 + C (2 * E.b₄) * X + C E.b₆).coeff 2 = E.b₂ := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have hR : (C 4 * ((X - C r₁) * (X - C r₂) * (X - C r₃))).coeff 2 = -4 * (r₁ + r₂ + r₃) := by
      have hexp : C 4 * ((X - C r₁) * (X - C r₂) * (X - C r₃)) =
          C 4 * X ^ 3 + C (-4 * (r₁ + r₂ + r₃)) * X ^ 2 +
            C (4 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁)) * X + C (-4 * (r₁ * r₂ * r₃)) := by
        simp only [map_neg, map_mul, map_add, map_ofNat]
        ring
      rw [hexp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    rw [hL, hR] at h
    exact h
  have hb₄ : E.b₄ = 2 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) := by
    have h := congrArg (fun q : K[X] => q.coeff 1) (hp_def.symm.trans hprod)
    have hL : (C 4 * X ^ 3 + C E.b₂ * X ^ 2 + C (2 * E.b₄) * X + C E.b₆).coeff 1 = 2 * E.b₄ := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have hR : (C 4 * ((X - C r₁) * (X - C r₂) * (X - C r₃))).coeff 1 =
        4 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) := by
      have hexp : C 4 * ((X - C r₁) * (X - C r₂) * (X - C r₃)) =
          C 4 * X ^ 3 + C (-4 * (r₁ + r₂ + r₃)) * X ^ 2 +
            C (4 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁)) * X + C (-4 * (r₁ * r₂ * r₃)) := by
        simp only [map_neg, map_mul, map_add, map_ofNat]
        ring
      rw [hexp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    rw [hL, hR] at h
    have : (2 : K) * (E.b₄ - 2 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁)) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
  have hb₆ : E.b₆ = -4 * (r₁ * r₂ * r₃) := by
    have h := congrArg (fun q : K[X] => q.coeff 0) (hp_def.symm.trans hprod)
    have hL : (C 4 * X ^ 3 + C E.b₂ * X ^ 2 + C (2 * E.b₄) * X + C E.b₆).coeff 0 = E.b₆ := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have hR : (C 4 * ((X - C r₁) * (X - C r₂) * (X - C r₃))).coeff 0 = -4 * (r₁ * r₂ * r₃) := by
      have hexp : C 4 * ((X - C r₁) * (X - C r₂) * (X - C r₃)) =
          C 4 * X ^ 3 + C (-4 * (r₁ + r₂ + r₃)) * X ^ 2 +
            C (4 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁)) * X + C (-4 * (r₁ * r₂ * r₃)) := by
        simp only [map_neg, map_mul, map_add, map_ofNat]
        ring
      rw [hexp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    rw [hL, hR] at h
    exact h
  obtain ⟨⟨a₁, d₁⟩, hd₁⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) r₁
  obtain ⟨⟨a₂, d₂⟩, hd₂⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) r₂
  obtain ⟨⟨a₃, d₃⟩, hd₃⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) r₃
  let d : 𝓞 K := (d₁ : 𝓞 K) * (d₂ : 𝓞 K) * (d₃ : 𝓞 K)
  have hd_ne : (algebraMap (𝓞 K) K d) ≠ 0 := by
    simp only [d, map_mul]
    exact mul_ne_zero
      (mul_ne_zero (nonZeroDivisors.coe_ne_zero d₁ |> (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr)
        (nonZeroDivisors.coe_ne_zero d₂ |> (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr))
      (nonZeroDivisors.coe_ne_zero d₃ |> (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr)
  let e₁ : 𝓞 K := d * (a₁ * (d₂ : 𝓞 K) * (d₃ : 𝓞 K))
  let e₂ : 𝓞 K := d * (a₂ * (d₁ : 𝓞 K) * (d₃ : 𝓞 K))
  let e₃ : 𝓞 K := d * (a₃ * (d₁ : 𝓞 K) * (d₂ : 𝓞 K))
  have he₁ : algebraMap (𝓞 K) K e₁ = (algebraMap (𝓞 K) K d) ^ 2 * r₁ := by
    simp only [e₁, d, map_mul]
    linear_combination -(algebraMap (𝓞 K) K d₁) * (algebraMap (𝓞 K) K d₂) ^ 2 *
      (algebraMap (𝓞 K) K d₃) ^ 2 * hd₁
  have he₂ : algebraMap (𝓞 K) K e₂ = (algebraMap (𝓞 K) K d) ^ 2 * r₂ := by
    simp only [e₂, d, map_mul]
    linear_combination -(algebraMap (𝓞 K) K d₁) ^ 2 * (algebraMap (𝓞 K) K d₂) *
      (algebraMap (𝓞 K) K d₃) ^ 2 * hd₂
  have he₃ : algebraMap (𝓞 K) K e₃ = (algebraMap (𝓞 K) K d) ^ 2 * r₃ := by
    simp only [e₃, d, map_mul]
    linear_combination -(algebraMap (𝓞 K) K d₁) ^ 2 * (algebraMap (𝓞 K) K d₂) ^ 2 *
      (algebraMap (𝓞 K) K d₃) * hd₃
  let C₁ : VariableChange K := ⟨1, 0, -E.a₁ / 2, -E.a₃ / 2⟩
  let C₂ : VariableChange K := ⟨(Units.mk0 (algebraMap (𝓞 K) K d) hd_ne)⁻¹, 0, 0, 0⟩
  refine ⟨e₁, e₂, e₃, C₂ * C₁, ?_⟩
  rw [mul_smul]
  have hW₁ : C₁ • (E : WeierstrassCurve K) = factoredCurve r₁ r₂ r₃ := by
    rw [WeierstrassCurve.b₂] at hb₂
    rw [WeierstrassCurve.b₄] at hb₄
    rw [WeierstrassCurve.b₆] at hb₆
    ext
    · simp only [variableChange_def, C₁, factoredCurve, inv_one, Units.val_one]
      field_simp; ring
    · simp only [variableChange_def, C₁, factoredCurve, inv_one, Units.val_one]
      field_simp
      linear_combination hb₂
    · simp only [variableChange_def, C₁, factoredCurve, inv_one, Units.val_one]
      field_simp; ring
    · simp only [variableChange_def, C₁, factoredCurve, inv_one, Units.val_one]
      field_simp
      linear_combination hb₄
    · simp only [variableChange_def, C₁, factoredCurve, inv_one, Units.val_one]
      field_simp
      linear_combination hb₆
  rw [hW₁]
  ext
  · simp [variableChange_def, C₂, factoredCurve]
  · simp only [variableChange_def, C₂, factoredCurve, inv_inv, Units.val_mk0,
      he₁, he₂, he₃]
    ring
  · simp [variableChange_def, C₂, factoredCurve]
  · simp only [variableChange_def, C₂, factoredCurve, inv_inv, Units.val_mk0,
      he₁, he₂, he₃]
    ring
  · simp only [variableChange_def, C₂, factoredCurve, inv_inv, Units.val_mk0,
      he₁, he₂, he₃]
    ring

end ReductionToFactored

end OMA.ExplicitTwoDescent

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain NumberField OMA.ExplicitTwoDescent in
theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H1_R1.H2 := by
  intro K _ _ _ E hE hsplits
  have : E.IsElliptic := hE
  obtain ⟨e₁, e₂, e₃, C, hCE⟩ := exists_factored_variableChange E hsplits
  let E' : WeierstrassCurve.Affine K :=
    factoredCurve (algebraMap (𝓞 K) K e₁) (algebraMap (𝓞 K) K e₂) (algebraMap (𝓞 K) K e₃)
  have hE'_ell : E'.IsElliptic := by
    have : (C • (E : WeierstrassCurve K)).IsElliptic := inferInstance
    rwa [hCE] at this
  have hΔ_ne : E'.Δ ≠ 0 := hE'_ell.isUnit.ne_zero
  rw [factoredCurve_Δ] at hΔ_ne
  have h12 : algebraMap (𝓞 K) K e₁ ≠ algebraMap (𝓞 K) K e₂ := by
    intro h
    apply hΔ_ne
    rw [h, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, zero_mul]
  have h23 : algebraMap (𝓞 K) K e₂ ≠ algebraMap (𝓞 K) K e₃ := by
    intro h
    apply hΔ_ne
    rw [h, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul]
  have h31 : algebraMap (𝓞 K) K e₃ ≠ algebraMap (𝓞 K) K e₁ := by
    intro h
    apply hΔ_ne
    rw [h, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
  let D : 𝓞 K := (e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)
  have hD_ne : algebraMap (𝓞 K) K D ≠ 0 := by
    simp only [D, map_mul, map_sub]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h23)) (sub_ne_zero.mpr h31)
  let S : Set (HeightOneSpectrum (𝓞 K)) :=
    HeightOneSpectrum.Support (𝓞 K) ((algebraMap (𝓞 K) K D)⁻¹)
  have hS_fin : S.Finite := HeightOneSpectrum.Support.finite (𝓞 K) ((algebraMap (𝓞 K) K D)⁻¹)
  have hD_unit : ∀ v ∉ S, v.valuation K (algebraMap (𝓞 K) K D) = 1 := by
    intro v hv
    have hnotgt : ¬ (1 < v.valuation K ((algebraMap (𝓞 K) K D)⁻¹)) := hv
    have hle_inv : (v.valuation K (algebraMap (𝓞 K) K D))⁻¹ ≤ 1 := by
      simpa only [map_inv₀] using le_of_not_gt hnotgt
    have hv_ne0 : v.valuation K (algebraMap (𝓞 K) K D) ≠ 0 :=
      (v.valuation K).ne_zero_iff.mpr hD_ne
    have hge1 : 1 ≤ v.valuation K (algebraMap (𝓞 K) K D) := by
      calc (1 : WithZero (Multiplicative ℤ))
          = v.valuation K (algebraMap (𝓞 K) K D) * (v.valuation K (algebraMap (𝓞 K) K D))⁻¹ :=
            (mul_inv_cancel₀ hv_ne0).symm
        _ ≤ v.valuation K (algebraMap (𝓞 K) K D) * 1 := by gcongr
        _ = v.valuation K (algebraMap (𝓞 K) K D) := mul_one _
    exact le_antisymm (v.valuation_le_one D) hge1
  have hv12 : ∀ v ∉ S, v.valuation K (algebraMap (𝓞 K) K (e₁ - e₂)) = 1 := fun v hv =>
    valuation_factor_eq_one v (x := e₁ - e₂) (y := (e₂ - e₃) * (e₃ - e₁)) (by
      have : (e₁ - e₂) * ((e₂ - e₃) * (e₃ - e₁)) = D := by dsimp only [D]; ring
      rw [this]; exact hD_unit v hv)
  have hv23 : ∀ v ∉ S, v.valuation K (algebraMap (𝓞 K) K (e₂ - e₃)) = 1 := fun v hv =>
    valuation_factor_eq_one v (x := e₂ - e₃) (y := (e₁ - e₂) * (e₃ - e₁)) (by
      have : (e₂ - e₃) * ((e₁ - e₂) * (e₃ - e₁)) = D := by dsimp only [D]; ring
      rw [this]; exact hD_unit v hv)
  have hv31 : ∀ v ∉ S, v.valuation K (algebraMap (𝓞 K) K (e₃ - e₁)) = 1 := fun v hv =>
    valuation_factor_eq_one v (x := e₃ - e₁) (y := (e₁ - e₂) * (e₂ - e₃)) (by
      have : (e₃ - e₁) * ((e₁ - e₂) * (e₂ - e₃)) = D := by dsimp only [D]; ring
      rw [this]; exact hD_unit v hv)
  have hv13 : ∀ v ∉ S, v.valuation K (algebraMap (𝓞 K) K (e₁ - e₃)) = 1 := fun v hv => by
    have : e₁ - e₃ = -(e₃ - e₁) := by ring
    rw [this, map_neg, Valuation.map_neg]
    exact hv31 v hv
  have hv21 : ∀ v ∉ S, v.valuation K (algebraMap (𝓞 K) K (e₂ - e₁)) = 1 := fun v hv => by
    have : e₂ - e₁ = -(e₁ - e₂) := by ring
    rw [this, map_neg, Valuation.map_neg]
    exact hv12 v hv
  let swap12 := eqPointAddEquiv
    (factoredCurve_swap12 (algebraMap (𝓞 K) K e₁) (algebraMap (𝓞 K) K e₂) (algebraMap (𝓞 K) K e₃))
  let ψ₁ : E'.Point → selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2) := fun P =>
    ⟨descentFun h12 h31.symm P, descentFun_mem_selmerGroup h12 h31.symm S hv12 hv13 P⟩
  let ψ₂ : E'.Point → selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2) := fun P =>
    ⟨descentFun h12.symm h23 (swap12 P),
      descentFun_mem_selmerGroup h12.symm h23 S hv21 hv23 (swap12 P)⟩
  let f' : E'.Point →+ Additive (selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2) ×
      selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2)) := {
    toFun := fun P => Additive.ofMul (ψ₁ P, ψ₂ P)
    map_zero' := by
      change Additive.ofMul (ψ₁ 0, ψ₂ 0) = Additive.ofMul (1, 1)
      congr 1
      ext
      · exact descentFun_zero h12 h31.symm
      · change descentFun h12.symm h23 (swap12 0) = 1
        rw [map_zero, descentFun_zero]
    map_add' := fun P Q => by
      change Additive.ofMul (ψ₁ (P + Q), ψ₂ (P + Q)) =
        Additive.ofMul (ψ₁ P * ψ₁ Q, ψ₂ P * ψ₂ Q)
      congr 1
      ext
      · exact descentFun_add h12 h31.symm P Q
      · change descentFun h12.symm h23 (swap12 (P + Q)) =
          descentFun h12.symm h23 (swap12 P) * descentFun h12.symm h23 (swap12 Q)
        rw [map_add, descentFun_add]
  }
  let iso : E'.Point ≃+ E.Point :=
    (eqPointAddEquiv hCE.symm).trans (variableChangeAddEquiv E C)
  let f : E.Point →+ Additive (selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2) ×
      selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2)) :=
    f'.comp iso.symm.toAddMonoidHom
  refine ⟨S, hS_fin, f, ?_⟩
  intro P hP
  have hker' : f' (iso.symm P) = 0 := hP
  have hpair : (ψ₁ (iso.symm P), ψ₂ (iso.symm P)) = (1, 1) := Additive.ofMul.injective hker'
  have hφ₁ : descentFun h12 h31.symm (iso.symm P) = 1 :=
    congrArg Subtype.val (congrArg Prod.fst hpair)
  have hφ₂ : descentFun h12.symm h23 (swap12 (iso.symm P)) = 1 :=
    congrArg Subtype.val (congrArg Prod.snd hpair)
  obtain ⟨Q', hQ'⟩ := kernel_subset_two_mul h12 h23 h31 (iso.symm P) hφ₁ hφ₂
  refine ⟨iso Q', ?_⟩
  change (2 : ℕ) • iso Q' = P
  rw [← map_nsmul, hQ', iso.apply_symm_apply]
