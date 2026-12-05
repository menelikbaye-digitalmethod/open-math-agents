import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R2
import Mathlib

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H2.R2.H2
-- Credit: @JoakimMunkhammar
-- Coordinate-change helpers adapted from PR #130522 (@perturbedmuffin),
-- with earlier contributions credited there to Michael Stoll and @nijv.
-- Complex-multiplication helpers adapted from PR #148909 (@thijsmissiaen).
-- The descent and cohomology argument proves the complete registered H2.

-- Source section: IsogenyPoints.lean

/-!
Coordinate equivalences adapted from PR #130522 by perturbedmuffin (itself
crediting PR #124436, Michael Stoll and nijv). Complex multiplication point
endomorphism adapted from PR #148909 by thijsmissiaen.
-/

namespace BSDIsogenyPoints

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

universe u v

def curve {K : Type u} [CommRing K] (b : K) : WeierstrassCurve.Affine K :=
  ⟨0, 0, 0, b, 0⟩

section Field

variable {K : Type u} [Field K] [CharZero K]

omit [CharZero K] in
theorem curve_delta (b : K) : (curve b).Δ = -64 * b ^ 3 := by
  simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem curve_delta_ne_zero {b : K} (hb : b ≠ 0) : (curve b).Δ ≠ 0 := by
  rw [curve_delta]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hb)

omit [CharZero K] in
theorem equation_iff (b x y : K) : (curve b).Equation x y ↔ y ^ 2 = x ^ 3 + b * x := by
  simp [WeierstrassCurve.Affine.equation_iff, curve]

theorem nonsingular_of_equation {b x y : K} (hb : b ≠ 0)
    (h : y ^ 2 = x ^ 3 + b * x) : (curve b).Nonsingular x y :=
  (curve b).equation_iff_nonsingular_of_Δ_ne_zero (curve_delta_ne_zero hb) |>.mp
    ((equation_iff b x y).mpr h)


end Field

set_option maxHeartbeats 1500000 in
theorem geometric_variableChange_equiv {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (C : VariableChange F) [W.IsElliptic] :
    ∃ e : (C • W).toAffine.Point ≃+ W.toAffine.Point,
      ∀ (x y : F) (h : (C • W).toAffine.Nonsingular x y),
      ∃ h' : W.toAffine.Nonsingular ((C.u : F)^2*x+C.r) ((C.u : F)^3*y+(C.u : F)^2*C.s*x+C.t),
      e (.some x y h) = .some _ _ h' := by
  have variableChange_negY (x y : F) :
      W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
          ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
        = (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
    simp [negY, variableChange_a₁, variableChange_a₃]
    field


  have variableChange_negY_ne {x₁ x₂ y₁ y₂ : F}
      (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
      ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
        (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t = W.toAffine.negY
          ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    intro ⟨hX, hY⟩
    have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
    subst hx
    rw [variableChange_negY] at hY
    exact hxy ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY)⟩

  have variableChange_addX (x₁ x₂ ℓ : F) :
      W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * ℓ + C.s)
        = (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
    simp [addX, variableChange_a₁, variableChange_a₂]
    field

  have variableChange_negAddY (x₁ x₂ y₁ ℓ : F) :
      W.toAffine.negAddY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
          ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
        = (C.u : F) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
          + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
    simp [negAddY, addX, variableChange_a₁, variableChange_a₂]
    field

  have variableChange_addY (x₁ x₂ y₁ ℓ : F) :
      W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
          ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
        = (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
          + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
    simp only [addY, variableChange_negAddY, variableChange_addX, variableChange_negY]

  have variableChange_slope {x₁ x₂ y₁ y₂ : F}
      (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
      (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
      W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
          ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
          ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
        = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    rcases eq_or_ne x₁ x₂ with rfl | hx
    · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
      obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
      have hΦy : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t
          ≠ W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
              ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
        rw [variableChange_negY]
        exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
      rw [W.toAffine.slope_of_Y_ne rfl hΦy, (C • W).toAffine.slope_of_Y_ne rfl hy,
        ← mul_div_assoc, div_add' _ _ _ (sub_ne_zero.mpr hy),
        div_eq_div_iff (sub_ne_zero.mpr hΦy) (sub_ne_zero.mpr hy)]
      simp [negY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄]
      field
    · have hΦx : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
        simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
      rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
      have h1 := sub_ne_zero.mpr hΦx
      have h2 := sub_ne_zero.mpr hx
      field


  have variableChange_equation (x y : F) :
      W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
          ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
        ↔ (C • W).toAffine.Equation x y := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    simp only [equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val, field]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h

  let f : (C • W).toAffine.Point → W.toAffine.Point
    | .zero => .zero
    | .some x y h => .some ((C.u : F)^2*x+C.r) ((C.u : F)^3*y+(C.u : F)^2*C.s*x+C.t)
        (equation_iff_nonsingular.mp
          ((variableChange_equation x y).mpr (equation_iff_nonsingular.mpr h)))
  have f0 : f 0 = 0 := rfl
  have fs {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
      f (.some x y h) = .some ((C.u : F)^2*x+C.r) ((C.u : F)^3*y+(C.u : F)^2*C.s*x+C.t)
        (equation_iff_nonsingular.mp
          ((variableChange_equation x y).mpr (equation_iff_nonsingular.mpr h))) := rfl
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have eq_some (V : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ = y₂)
      {h₁ : V.toAffine.Nonsingular x₁ y₁} {h₂ : V.toAffine.Nonsingular x₂ y₂} :
      (some x₁ y₁ h₁ : V.toAffine.Point) = some x₂ y₂ h₂ := by subst hx hy; rfl
  have injF : Function.Injective f := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    · rfl
    · simp [f] at h
    · simp [f] at h
    · rw [fs h₁, fs h₂] at h
      injection h with hX hY
      have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
      exact eq_some (C • W) hx
        (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY - (C.u : F)^2 * C.s * hx))
  have surF : Function.Surjective f := by
    rintro (_ | ⟨X,Y,h⟩)
    · exact ⟨0, f0⟩
    · let x := (X-C.r)/(C.u : F)^2
      let y := (Y-((C.u : F)^2*C.s*x+C.t))/(C.u : F)^3
      have hx : (C.u : F)^2*x+C.r = X := by dsimp [x]; field
      have hy : (C.u : F)^3*y+(C.u : F)^2*C.s*x+C.t = Y := by dsimp only [y]; field
      have eq' : (C • W).toAffine.Equation x y := (variableChange_equation x y).mp <|
        hx ▸ hy ▸ (equation_iff_nonsingular.mpr h)
      exact ⟨.some x y (equation_iff_nonsingular.mp eq'), eq_some W hx hy⟩
  let g : (C • W).toAffine.Point →+ W.toAffine.Point := {
    toFun := f
    map_zero' := f0
    map_add' := by
      rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
      any_goals rfl
      simp only [fs]
      have e₁ : (C • W).toAffine.Equation x₁ y₁ := equation_iff_nonsingular.mpr h₁
      have e₂ : (C • W).toAffine.Equation x₂ y₂ := equation_iff_nonsingular.mpr h₂
      by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
      · rw [add_of_Y_eq hxy.1 hxy.2, f0]
        refine (add_of_Y_eq ?_ ?_).symm
        · rw [hxy.1]
        · rw [variableChange_negY, hxy.2, hxy.1]
      · rw [add_some hxy, add_some (variableChange_negY_ne hxy)]
        simp only [f, variableChange_slope e₁ e₂ hxy, variableChange_addX, variableChange_addY] }
  exact ⟨AddEquiv.ofBijective g ⟨injF,surF⟩, fun x y h ↦ ⟨_,fs h⟩⟩


section Scaling

variable {K : Type u} [Field K] [DecidableEq K]

noncomputable def curvePointEquiv {E F : WeierstrassCurve.Affine K} (h : E = F) :
    E.Point ≃+ F.Point := by
  subst F
  exact AddEquiv.refl _

theorem curvePointEquiv_some {E F : WeierstrassCurve.Affine K} (hEF : E = F)
    {x y : K} (h : E.Nonsingular x y) :
    ∃ h' : F.Nonsingular x y, curvePointEquiv hEF (.some x y h) = .some x y h' := by
  subst F
  exact ⟨h, rfl⟩


variable [CharZero K]

/-- Coordinate scaling, obtained from the general change-of-variable equivalence. -/
theorem exists_scale_equiv {b c a : K} (hb : b ≠ 0) (ha : a ≠ 0)
    (hc : c = a ^ 4 * b) :
    ∃ e : (curve b).Point ≃+ (curve c).Point,
      ∀ (x y : K) (h : (curve b).Nonsingular x y),
        ∃ h' : (curve c).Nonsingular (a ^ 2 * x) (a ^ 3 * y),
          e (.some x y h) = .some _ _ h' := by
  have hc0 : c ≠ 0 := by rw [hc]; exact mul_ne_zero (pow_ne_zero 4 ha) hb
  let : (curve c).IsElliptic := ⟨isUnit_iff_ne_zero.mpr (curve_delta_ne_zero hc0)⟩
  let C : VariableChange K := ⟨Units.mk0 a ha, 0, 0, 0⟩
  have hC : C • curve c = curve b := by
    ext <;> simp [C, curve, variableChange_def, hc]
    field_simp
  obtain ⟨e₀, he₀⟩ := geometric_variableChange_equiv (curve c) C
  let e := (curvePointEquiv hC.symm).trans e₀
  refine ⟨e, ?_⟩
  intro x y h
  obtain ⟨h', hh'⟩ := curvePointEquiv_some hC.symm h
  change ∃ h'', e₀ (curvePointEquiv hC.symm (.some x y h)) = .some _ _ h''
  rw [hh']
  simpa [C] using he₀ x y h'

end Scaling

section PointCM

lemma zeta_ne_zero {L : Type*} [Field L] (ζ : L) (hζ : ζ ^ 2 = -1) : ζ ≠ 0 := by
  intro h0
  rw [h0, zero_pow (by decide : 2 ≠ 0)] at hζ
  exact one_ne_zero (neg_eq_zero.mp hζ.symm)

lemma equation_cm {L : Type*} [Field L] (W : WeierstrassCurve.Affine L)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₆ : W.a₆ = 0)
    (ζ : L) (hζ : ζ ^ 2 = -1) {x y : L} (h : W.Equation x y) :
    W.Equation (-x) (ζ * y) := by
  rw [WeierstrassCurve.Affine.equation_iff, ha₁, ha₂, ha₃, ha₆] at h ⊢
  linear_combination y ^ 2 * hζ - h

lemma nonsingular_cm {L : Type*} [Field L] (W : WeierstrassCurve.Affine L)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₆ : W.a₆ = 0)
    (ζ : L) (hζ : ζ ^ 2 = -1) {x y : L} (h : W.Nonsingular x y) :
    W.Nonsingular (-x) (ζ * y) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff'] at h ⊢
  refine ⟨equation_cm W ha₁ ha₂ ha₃ ha₆ ζ hζ h.1, ?_⟩
  rw [ha₁, ha₂, ha₃] at h ⊢
  rcases h.2 with hx | hy
  · left
    convert hx using 1
    ring
  · right
    have heq : 2 * (ζ * y) + 0 * (-x) + 0 = ζ * (2 * y + 0 * x + 0) := by ring
    rw [heq]
    exact mul_ne_zero (zeta_ne_zero ζ hζ) hy

lemma slope_cm {L : Type*} [Field L] [DecidableEq L] (W : WeierstrassCurve.Affine L)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (ζ : L) (hζ : ζ ^ 2 = -1) (x₁ x₂ y₁ y₂ : L) :
    W.slope (-x₁) (-x₂) (ζ * y₁) (ζ * y₂) = -ζ * W.slope x₁ x₂ y₁ y₂ := by
  have hζ0 : ζ ≠ 0 := zeta_ne_zero ζ hζ
  by_cases hx : x₁ = x₂
  · subst hx
    by_cases hy : y₁ = W.negY x₁ y₂
    · have hy' : ζ * y₁ = W.negY (-x₁) (ζ * y₂) := by
        simp only [WeierstrassCurve.Affine.negY, ha₁, ha₃] at hy ⊢
        linear_combination ζ * hy
      rw [WeierstrassCurve.Affine.slope_of_Y_eq rfl hy,
        WeierstrassCurve.Affine.slope_of_Y_eq rfl hy', mul_zero]
    · have hy' : ζ * y₁ ≠ W.negY (-x₁) (ζ * y₂) := by
        intro h
        apply hy
        simp only [WeierstrassCurve.Affine.negY, ha₁, ha₃] at h ⊢
        apply mul_left_cancel₀ hζ0
        linear_combination h
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl hy']
      simp only [WeierstrassCurve.Affine.negY, ha₁, ha₂, ha₃]
      have h2y_eq : y₁ - (-y₁ - 0 * x₁ - 0) = 2 * y₁ := by ring
      have h2y'_eq : ζ * y₁ - (-(ζ * y₁) - 0 * -x₁ - 0) = ζ * (2 * y₁) := by ring
      rw [h2y_eq, h2y'_eq]
      by_cases h2y : 2 * y₁ = 0
      · simp [h2y]
      · rw [div_eq_iff (mul_ne_zero hζ0 h2y)]
        have hinv : -ζ * ((3 * x₁ ^ 2 + 2 * 0 * x₁ + W.a₄ - 0 * y₁) / (2 * y₁)) *
            (ζ * (2 * y₁)) = -(ζ ^ 2) * (3 * x₁ ^ 2 + W.a₄) := by
          calc
            -ζ * ((3 * x₁ ^ 2 + 2 * 0 * x₁ + W.a₄ - 0 * y₁) / (2 * y₁)) * (ζ * (2 * y₁))
              = -(ζ ^ 2) * ((3 * x₁ ^ 2 + 2 * 0 * x₁ + W.a₄ - 0 * y₁) / (2 * y₁) * (2 * y₁)) := by
                ring
            _ = -(ζ ^ 2) * (3 * x₁ ^ 2 + W.a₄) := by
                rw [div_mul_cancel₀ _ h2y]
                ring
        rw [hinv, hζ]
        ring
  · have hx' : -x₁ ≠ -x₂ := fun h => hx (neg_injective h)
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx, WeierstrassCurve.Affine.slope_of_X_ne hx']
    have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hsub' : -x₁ - -x₂ ≠ 0 := sub_ne_zero.mpr hx'
    field_simp [hsub, hsub']
    ring

lemma addX_cm {L : Type*} [Field L] (W : WeierstrassCurve.Affine L)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ζ : L) (hζ : ζ ^ 2 = -1) (x₁ x₂ ℓ : L) :
    W.addX (-x₁) (-x₂) (-ζ * ℓ) = -W.addX x₁ x₂ ℓ := by
  simp only [WeierstrassCurve.Affine.addX, ha₁, ha₂]
  linear_combination ℓ ^ 2 * hζ

lemma addY_cm {L : Type*} [Field L] (W : WeierstrassCurve.Affine L)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ζ : L) (hζ : ζ ^ 2 = -1)
    (x₁ x₂ y₁ ℓ : L) :
    W.addY (-x₁) (-x₂) (ζ * y₁) (-ζ * ℓ) = ζ * W.addY x₁ x₂ y₁ ℓ := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, ha₁, ha₂, ha₃]
  linear_combination ζ * ℓ ^ 3 * hζ

def pointCM {L : Type*} [Field L] [DecidableEq L] (W : WeierstrassCurve.Affine L)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₆ : W.a₆ = 0)
    (ζ : L) (hζ : ζ ^ 2 = -1) : W.Point →+ W.Point where
  toFun
    | 0 => 0
    | .some x y h => .some (-x) (ζ * y) (nonsingular_cm W ha₁ ha₂ ha₃ ha₆ ζ hζ h)
  map_zero' := rfl
  map_add' := by
    have hζ0 : ζ ≠ 0 := zeta_ne_zero ζ hζ
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
    · have hx' : -x₁ = -x₂ := congr_arg Neg.neg hxy.1
      have hy' : ζ * y₁ = W.negY (-x₂) (ζ * y₂) := by
        simp only [WeierstrassCurve.Affine.negY, ha₁, ha₃] at hxy ⊢
        linear_combination ζ * hxy.2
      rw [Point.add_of_Y_eq hxy.1 hxy.2, Point.add_of_Y_eq hx' hy']
    · have hxy' : ¬(-x₁ = -x₂ ∧ ζ * y₁ = W.negY (-x₂) (ζ * y₂)) := by
        rintro ⟨hx', hy'⟩
        apply hxy
        refine ⟨neg_injective hx', ?_⟩
        simp only [WeierstrassCurve.Affine.negY, ha₁, ha₃] at hy' ⊢
        apply mul_left_cancel₀ hζ0
        linear_combination hy'
      rw [Point.add_some hxy, Point.add_some hxy']
      dsimp only
      rw [Point.some.injEq]
      refine ⟨?_, ?_⟩
      · rw [slope_cm W ha₁ ha₂ ha₃ ζ hζ, addX_cm W ha₁ ha₂ ζ hζ]
      · rw [slope_cm W ha₁ ha₂ ha₃ ζ hζ, addY_cm W ha₁ ha₂ ha₃ ζ hζ]

lemma pointCM_pointCM {L : Type*} [Field L] [DecidableEq L] (W : WeierstrassCurve.Affine L)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₆ : W.a₆ = 0)
    (ζ : L) (hζ : ζ ^ 2 = -1) (P : W.Point) :
    pointCM W ha₁ ha₂ ha₃ ha₆ ζ hζ (pointCM W ha₁ ha₂ ha₃ ha₆ ζ hζ P) = -P := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [pointCM, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Point.neg_some, Point.some.injEq,
      neg_neg, WeierstrassCurve.Affine.negY, ha₁, ha₃]
    exact ⟨trivial, by linear_combination y * hζ⟩

end PointCM

end BSDIsogenyPoints

-- Source section: CMAlgebra.lean

namespace BSDIsogenyCM

section Groups

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The descended degree-two map from a geometric scaling isomorphism and CM. -/
def descentMap (α : B ≃+ A) (I : A →+ A) : B →+ A :=
  α.toAddMonoidHom - I.comp α.toAddMonoidHom

/-- The map in the reverse direction. -/
def reverseMap (α : B ≃+ A) (I : A →+ A) : A →+ B :=
  α.symm.toAddMonoidHom.comp (AddMonoidHom.id A + I)

@[simp] lemma descentMap_apply (α : B ≃+ A) (I : A →+ A) (y : B) :
    descentMap α I y = α y - I (α y) := rfl

@[simp] lemma reverseMap_apply (α : B ≃+ A) (I : A →+ A) (x : A) :
    reverseMap α I x = α.symm (x + I x) := rfl

lemma reverse_descent (α : B ≃+ A) (I : A →+ A)
    (hI : ∀ x, I (I x) = -x) (y : B) :
    reverseMap α I (descentMap α I y) = (2 : ℕ) • y := by
  change α.symm ((α y - I (α y)) + I (α y - I (α y))) = (2 : ℕ) • y
  rw [I.map_sub, hI, sub_neg_eq_add]
  have heq : (α y - I (α y)) + (I (α y) + α y) = α y + α y := by abel
  rw [heq, map_add, AddEquiv.symm_apply_apply, two_nsmul]

lemma descent_reverse (α : B ≃+ A) (I : A →+ A)
    (hI : ∀ x, I (I x) = -x) (x : A) :
    descentMap α I (reverseMap α I x) = (2 : ℕ) • x := by
  simp only [descentMap_apply, reverseMap_apply, AddEquiv.apply_symm_apply, map_add, hI]
  rw [two_nsmul]
  abel

lemma descent_kernel (α : B ≃+ A) (I : A →+ A)
    (hI : ∀ x, I (I x) = -x) (y : B) (hy : descentMap α I y = 0) :
    (2 : ℕ) • y = 0 := by
  rw [← reverse_descent α I hI y, hy, map_zero]

lemma descent_natural_commuting
    (α : B ≃+ A) (I : A →+ A) (σA : A →+ A) (σB : B →+ B)
    (hα : ∀ y, σA (α y) = α (σB y))
    (hI : ∀ x, σA (I x) = I (σA x)) (y : B) :
    σA (descentMap α I y) = descentMap α I (σB y) := by
  simp only [descentMap_apply, map_sub, hI, hα]

lemma descent_natural_conjugating
    (α : B ≃+ A) (I : A →+ A) (σA : A →+ A) (σB : B →+ B)
    (hIsq : ∀ x, I (I x) = -x)
    (hα : ∀ y, σA (α y) = -(I (α (σB y))))
    (hI : ∀ x, σA (I x) = -(I (σA x))) (y : B) :
    σA (descentMap α I y) = descentMap α I (σB y) := by
  simp only [descentMap_apply, map_sub, hI, hα, map_neg, hIsq]
  abel

/-- Naturality across different fields, including the possible choice of the other square root. -/
lemma descent_natural_cases
    {A' B' : Type*} [AddCommGroup A'] [AddCommGroup B']
    (α : B ≃+ A) (I : A →+ A) (α' : B' ≃+ A') (I' : A' →+ A')
    (a : A →+ A') (b : B →+ B') (hI' : ∀ x, I' (I' x) = -x)
    (h : ((∀ y, a (α y) = α' (b y)) ∧ (∀ x, a (I x) = I' (a x))) ∨
         ((∀ y, a (α y) = -(I' (α' (b y)))) ∧ (∀ x, a (I x) = -(I' (a x)))))
    (y : B) :
    a (descentMap α I y) = descentMap α' I' (b y) := by
  rcases h with ⟨hα, hI⟩ | ⟨hα, hI⟩
  · simp only [descentMap_apply, map_sub, hI, hα]
  · simp only [descentMap_apply, map_sub, hI, hα, map_neg, hI']
    abel

lemma reverse_natural_cases
    {A' B' : Type*} [AddCommGroup A'] [AddCommGroup B']
    (α : B ≃+ A) (I : A →+ A) (α' : B' ≃+ A') (I' : A' →+ A')
    (a : A →+ A') (b : B →+ B') (hI' : ∀ x, I' (I' x) = -x)
    (h : ((∀ y, a (α y) = α' (b y)) ∧ (∀ x, a (I x) = I' (a x))) ∨
         ((∀ y, a (α y) = -(I' (α' (b y)))) ∧ (∀ x, a (I x) = -(I' (a x)))))
    (x : A) :
    b (reverseMap α I x) = reverseMap α' I' (a x) := by
  apply α'.injective
  simp only [reverseMap_apply, AddEquiv.apply_symm_apply]
  rcases h with ⟨hα, hI⟩ | ⟨hα, hI⟩
  · rw [← hα, AddEquiv.apply_symm_apply, map_add, hI]
  · have hbase := hα (α.symm (x + I x))
    rw [AddEquiv.apply_symm_apply, a.map_add, hI] at hbase
    have hh := congrArg I' hbase
    simp only [I'.map_add, I'.map_neg, hI', neg_neg] at hh
    calc
      α' (b (α.symm (x + I x))) = I' (a x) + a x := hh.symm
      _ = a x + I' (a x) := add_comm _ _

end Groups

section Fields

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

lemma root_ne_zero {i : K} (hi : i ^ 2 = -1) : i ≠ 0 := by
  intro hz
  rw [hz, zero_pow (by decide)] at hi
  norm_num at hi

lemma one_add_root_ne_zero {i : K} (hi : i ^ 2 = -1) : 1 + i ≠ 0 := by
  intro hz
  have heq : i = -1 := by linear_combination hz
  rw [heq] at hi
  norm_num at hi

lemma one_add_root_sq {i : K} (hi : i ^ 2 = -1) : (1 + i) ^ 2 = 2 * i := by
  linear_combination hi

lemma one_add_root_pow_four {i : K} (hi : i ^ 2 = -1) : (1 + i) ^ 4 = -4 := by
  calc
    (1 + i) ^ 4 = ((1 + i) ^ 2) ^ 2 := by ring
    _ = (2 * i) ^ 2 := by rw [one_add_root_sq hi]
    _ = -4 := by linear_combination 4 * hi

lemma conjugate_one_add {i : K} (hi : i ^ 2 = -1) : 1 - i = -i * (1 + i) := by
  linear_combination hi

lemma roots_eq_or_neg {i j : K} (hi : i ^ 2 = -1) (hj : j ^ 2 = -1) :
    j = i ∨ j = -i := by
  exact (sq_eq_sq_iff_eq_or_eq_neg).mp (hj.trans hi.symm)

lemma map_root_cases (f : K →+* L) {i : K} {j : L}
    (hi : i ^ 2 = -1) (hj : j ^ 2 = -1) : f i = j ∨ f i = -j := by
  apply roots_eq_or_neg hj
  rw [← map_pow, hi, map_neg, map_one]

lemma conjugate_inverse_one_add {i : K} (hi : i ^ 2 = -1) :
    (1 - i)⁻¹ = i * (1 + i)⁻¹ := by
  have hi0 := root_ne_zero hi
  have hu0 := one_add_root_ne_zero hi
  rw [conjugate_one_add hi, mul_inv_rev, ← neg_inv]
  have hiinv : i⁻¹ = -i := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination -hi
  rw [hiinv]
  ring

lemma map_inverse_one_add_of_eq (f : K →+* L) {i : K} {j : L}
    (hf : f i = j) : f ((1 + i)⁻¹) = (1 + j)⁻¹ := by
  simp only [map_inv₀, map_add, map_one, hf]

lemma map_inverse_one_add_of_neg (f : K →+* L) {i : K} {j : L}
    (hj : j ^ 2 = -1) (hf : f i = -j) :
    f ((1 + i)⁻¹) = j * (1 + j)⁻¹ := by
  rw [map_inv₀, map_add, map_one, hf, ← sub_eq_add_neg]
  exact conjugate_inverse_one_add hj

end Fields

end BSDIsogenyCM

-- Source section: CMPointMaps.lean
/- This file follows IsogenyPoints.lean and CMAlgebra.lean in the combined proof. -/

namespace BSDIsogenyCMPoints

open WeierstrassCurve WeierstrassCurve.Affine BSDIsogenyPoints BSDIsogenyCM

universe u

variable {K : Type u} [Field K] [CharZero K] [DecidableEq K]

lemma scaleBack_coefficient {i b : K} (hi : i ^ 2 = -1) :
    b = ((1 + i)⁻¹) ^ 4 * (-4 * b) := by
  rw [inv_pow, one_add_root_pow_four hi]
  field_simp

noncomputable def scaleBack (b : K) (hb : b ≠ 0) (i : K) (hi : i ^ 2 = -1) :
    (curve (-4 * b)).Point ≃+ (curve b).Point :=
  Classical.choose (exists_scale_equiv
    (mul_ne_zero (by norm_num : (-4 : K) ≠ 0) hb)
    (inv_ne_zero (one_add_root_ne_zero hi)) (scaleBack_coefficient hi))

lemma scaleBack_some (b : K) (hb : b ≠ 0) (i : K) (hi : i ^ 2 = -1)
    (x y : K) (h : (curve (-4 * b)).Nonsingular x y) :
    ∃ h' : (curve b).Nonsingular (((1 + i)⁻¹)^2*x) (((1 + i)⁻¹)^3*y),
      scaleBack b hb i hi (.some x y h) = .some _ _ h' :=
  Classical.choose_spec (exists_scale_equiv
    (mul_ne_zero (by norm_num : (-4 : K) ≠ 0) hb)
    (inv_ne_zero (one_add_root_ne_zero hi)) (scaleBack_coefficient hi)) x y h

def cm (b i : K) (hi : i ^ 2 = -1) : (curve b).Point →+ (curve b).Point :=
  pointCM (curve b) rfl rfl rfl rfl i hi

lemma cm_some (b i : K) (hi : i ^ 2 = -1) (x y : K)
    (h : (curve b).Nonsingular x y) :
    cm b i hi (.some x y h) =
      .some (-x) (i*y) (nonsingular_cm (curve b) rfl rfl rfl rfl i hi h) := rfl

lemma cm_squared (b i : K) (hi : i ^ 2 = -1) (P : (curve b).Point) :
    cm b i hi (cm b i hi P) = -P :=
  pointCM_pointCM (curve b) rfl rfl rfl rfl i hi P

noncomputable def forward (b : K) (hb : b ≠ 0) (i : K) (hi : i ^ 2 = -1) :
    (curve (-4 * b)).Point →+ (curve b).Point :=
  descentMap (scaleBack b hb i hi) (cm b i hi)

noncomputable def backward (b : K) (hb : b ≠ 0) (i : K) (hi : i ^ 2 = -1) :
    (curve b).Point →+ (curve (-4 * b)).Point :=
  reverseMap (scaleBack b hb i hi) (cm b i hi)

lemma backward_forward (b : K) (hb : b ≠ 0) (i : K) (hi : i ^ 2 = -1)
    (P : (curve (-4 * b)).Point) :
    backward b hb i hi (forward b hb i hi P) = (2 : ℕ) • P :=
  reverse_descent (scaleBack b hb i hi) (cm b i hi) (cm_squared b i hi) P

/-- Coordinate description of a coefficient-field map on an already identified curve. -/
def MapsCoordinates (f : K →+* K) {b : K}
    (g : (curve b).Point →+ (curve b).Point) : Prop :=
  ∀ (x y : K) (h : (curve b).Nonsingular x y),
    ∃ h' : (curve b).Nonsingular (f x) (f y),
      g (.some x y h) = .some (f x) (f y) h'

lemma cm_natural_eq (b i : K) (hi : i ^ 2 = -1) (f : K →+* K)
    (A : (curve b).Point →+ (curve b).Point) (hA : MapsCoordinates f A)
    (hf : f i = i) (P : (curve b).Point) :
    A (cm b i hi P) = cm b i hi (A P) := by
  cases P with
  | zero =>
    change A (cm b i hi 0) = cm b i hi (A 0)
    simp only [map_zero]
  | some x y h =>
    obtain ⟨h', hP⟩ := hA x y h
    obtain ⟨h'', hIP⟩ := hA (-x) (i*y)
      (nonsingular_cm (curve b) rfl rfl rfl rfl i hi h)
    change A (.some (-x) (i*y) _) = _
    rw [hIP, hP]
    simp [cm, pointCM, hf]

lemma cm_natural_neg (b i : K) (hi : i ^ 2 = -1) (f : K →+* K)
    (A : (curve b).Point →+ (curve b).Point) (hA : MapsCoordinates f A)
    (hf : f i = -i) (P : (curve b).Point) :
    A (cm b i hi P) = -(cm b i hi (A P)) := by
  cases P with
  | zero =>
    change A (cm b i hi 0) = -(cm b i hi (A 0))
    simp only [map_zero, neg_zero]
  | some x y h =>
    obtain ⟨h', hP⟩ := hA x y h
    obtain ⟨h'', hIP⟩ := hA (-x) (i*y)
      (nonsingular_cm (curve b) rfl rfl rfl rfl i hi h)
    change A (.some (-x) (i*y) _) = _
    rw [hIP, hP]
    rw [cm_some, Point.neg_some, Point.some.injEq]
    constructor
    · exact map_neg f x
    · simp [hf, WeierstrassCurve.Affine.negY, curve]

lemma scaleBack_natural_eq (b : K) (hb : b ≠ 0) (i : K) (hi : i ^ 2 = -1)
    (f : K →+* K) (A : (curve b).Point →+ (curve b).Point)
    (B : (curve (-4*b)).Point →+ (curve (-4*b)).Point)
    (hA : MapsCoordinates f A) (hB : MapsCoordinates f B) (hf : f i = i)
    (P : (curve (-4*b)).Point) :
    A (scaleBack b hb i hi P) = scaleBack b hb i hi (B P) := by
  cases P with
  | zero =>
    change A (scaleBack b hb i hi 0) = scaleBack b hb i hi (B 0)
    simp only [map_zero]
  | some x y h =>
    obtain ⟨h₁, he₁⟩ := scaleBack_some b hb i hi x y h
    obtain ⟨h₂, he₂⟩ := hB x y h
    obtain ⟨h₃, he₃⟩ := hA _ _ h₁
    obtain ⟨h₄, he₄⟩ := scaleBack_some b hb i hi (f x) (f y) h₂
    rw [he₁, he₃, he₂, he₄]
    rw [Point.some.injEq]
    simp [hf]

lemma scaleBack_natural_neg (b : K) (hb : b ≠ 0) (i : K) (hi : i ^ 2 = -1)
    (f : K →+* K) (A : (curve b).Point →+ (curve b).Point)
    (B : (curve (-4*b)).Point →+ (curve (-4*b)).Point)
    (hA : MapsCoordinates f A) (hB : MapsCoordinates f B) (hf : f i = -i)
    (P : (curve (-4*b)).Point) :
    A (scaleBack b hb i hi P) = -(cm b i hi (scaleBack b hb i hi (B P))) := by
  cases P with
  | zero =>
    change A (scaleBack b hb i hi 0) = -(cm b i hi (scaleBack b hb i hi (B 0)))
    simp only [map_zero, neg_zero]
  | some x y h =>
    obtain ⟨h₁, he₁⟩ := scaleBack_some b hb i hi x y h
    obtain ⟨h₂, he₂⟩ := hB x y h
    obtain ⟨h₃, he₃⟩ := hA _ _ h₁
    obtain ⟨h₄, he₄⟩ := scaleBack_some b hb i hi (f x) (f y) h₂
    rw [he₁, he₃, he₂, he₄]
    rw [cm_some, Point.neg_some, Point.some.injEq]
    simp only [WeierstrassCurve.Affine.negY, curve,
      map_mul, map_pow, map_inverse_one_add_of_neg f hi hf]
    constructor
    · linear_combination (((1+i)⁻¹)^2 * f x) * hi
    · linear_combination (i * ((1+i)⁻¹)^3 * f y) * hi

lemma forward_natural (b : K) (hb : b ≠ 0) (i : K) (hi : i ^ 2 = -1)
    (f : K →+* K) (A : (curve b).Point →+ (curve b).Point)
    (B : (curve (-4*b)).Point →+ (curve (-4*b)).Point)
    (hA : MapsCoordinates f A) (hB : MapsCoordinates f B)
    (P : (curve (-4*b)).Point) :
    A (forward b hb i hi P) = forward b hb i hi (B P) := by
  apply descent_natural_cases
    (scaleBack b hb i hi) (cm b i hi) (scaleBack b hb i hi) (cm b i hi)
    A B (cm_squared b i hi) _ P
  rcases map_root_cases f hi hi with hf | hf
  · exact Or.inl ⟨scaleBack_natural_eq b hb i hi f A B hA hB hf,
      cm_natural_eq b i hi f A hA hf⟩
  · exact Or.inr ⟨scaleBack_natural_neg b hb i hi f A B hA hB hf,
      cm_natural_neg b i hi f A hA hf⟩

lemma backward_natural (b : K) (hb : b ≠ 0) (i : K) (hi : i ^ 2 = -1)
    (f : K →+* K) (A : (curve b).Point →+ (curve b).Point)
    (B : (curve (-4*b)).Point →+ (curve (-4*b)).Point)
    (hA : MapsCoordinates f A) (hB : MapsCoordinates f B)
    (P : (curve b).Point) :
    B (backward b hb i hi P) = backward b hb i hi (A P) := by
  apply reverse_natural_cases
    (scaleBack b hb i hi) (cm b i hi) (scaleBack b hb i hi) (cm b i hi)
    A B (cm_squared b i hi) _ P
  rcases map_root_cases f hi hi with hf | hf
  · exact Or.inl ⟨scaleBack_natural_eq b hb i hi f A B hA hB hf,
      cm_natural_eq b i hi f A hA hf⟩
  · exact Or.inr ⟨scaleBack_natural_neg b hb i hi f A B hA hB hf,
      cm_natural_neg b i hi f A hA hf⟩

end BSDIsogenyCMPoints

-- Source section: IsogenySha.lean

/-!
Functoriality of the registered Tate--Shafarevich group under geometric point
maps, including the kernel bound obtained from a composite equal to doubling.

The coefficient restriction argument is adapted from the public proof in
lefttosolve2/open-math-agents PR #130522 (perturbedmuffin). The proof of
additivity on the standard resolution follows the coefficient-negation proof
in PR #148909 (thijsmissiaen). No theorem asserted by those PRs is assumed.
-/

namespace BSDIsogenySha

open CategoryTheory ContinuousCohomology TopRep
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

universe u v

lemma resolutionMap_add {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep k G} {Y : TopRep k H}
    (φ : H →ₜ* G) (f g : TopRep.res φ X ⟶ Y) (i : ℕ) :
    resolutionMap φ (f + g) i = resolutionMap φ f i + resolutionMap φ g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [resolutionMap_succ, resolutionMap_succ, resolutionMap_succ, ih]
    ext F x
    rfl

lemma cochainsMap_add {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep k G} {Y : TopRep k H}
    (φ : H →ₜ* G) (f g : TopRep.res φ X ⟶ Y) :
    cochainsMap φ (f + g) = cochainsMap φ f + cochainsMap φ g := by
  ext i : 1
  apply ConcreteCategory.hom_ext
  intro x
  exact Subtype.ext (congr($(resolutionMap_add φ f g (i + 1)).hom x.1))

lemma cohomologyMap_add {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep k G} {Y : TopRep k H}
    (φ : H →ₜ* G) (f g : TopRep.res φ X ⟶ Y) (n : ℕ) :
    ContinuousCohomology.map φ (f + g) n =
      ContinuousCohomology.map φ f n + ContinuousCohomology.map φ g n := by
  change (HomologicalComplex.homologyFunctor (TopModuleCat k) (ComplexShape.up ℕ) n).map
      (cochainsMap φ (f + g)) =
    (HomologicalComplex.homologyFunctor (TopModuleCat k) (ComplexShape.up ℕ) n).map
      (cochainsMap φ f) +
    (HomologicalComplex.homologyFunctor (TopModuleCat k) (ComplexShape.up ℕ) n).map
      (cochainsMap φ g)
  rw [cochainsMap_add, Functor.map_add]

lemma restrictionNaturality {G H : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X Y : TopRep ℤ G} (φ : H →ₜ* G) (f : X ⟶ Y) (n : ℕ) :
    CategoryStruct.comp (ContinuousCohomology.map (ContinuousMonoidHom.id G) f n)
      (ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) Y)) n) =
      CategoryStruct.comp (ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) n)
        (ContinuousCohomology.map (X := res (φ : H →* G) X) (Y := res (φ : H →* G) Y)
          (ContinuousMonoidHom.id H) ((resFunctor (φ : H →* G)).map f) n) := by
  have h₁ := ContinuousCohomology.map_comp (X := X) (Y := Y) (Z := res φ.toMonoidHom Y)
    (ContinuousMonoidHom.id G) φ f (𝟙 _) n
  have h₂ := ContinuousCohomology.map_comp (X := X) (Y := res φ.toMonoidHom X)
    (Z := res φ.toMonoidHom Y) φ (ContinuousMonoidHom.id H) (𝟙 _)
      ((resFunctor φ.toMonoidHom).map f) n
  exact h₁.symm.trans h₂

lemma coefficientComp {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y Z : TopRep ℤ G} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    CategoryStruct.comp (ContinuousCohomology.map (ContinuousMonoidHom.id G) f n)
      (ContinuousCohomology.map (ContinuousMonoidHom.id G) g n) =
      ContinuousCohomology.map (ContinuousMonoidHom.id G) (CategoryStruct.comp f g) n := by
  exact (ContinuousCohomology.map_comp (X := X) (Y := Y) (Z := Z)
    (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G) f g n).symm

lemma mapsLocalZero {K : Type u} [Field K] {V : Type v}
    (k : V → Type u) [∀ v, Field (k v)] [∀ v, Algebra K (k v)]
    {A B : TopRep ℤ (Field.absoluteGaloisGroup K)} (f : A ⟶ B)
    {n : ℕ} {x : continuousCohomology n A} (hx : x ∈ tateShafarevich k A n) :
    (ContinuousCohomology.map (ContinuousMonoidHom.id _) f n).hom x ∈
      tateShafarevich k B n := by
  rw [mem_tateShafarevich] at hx ⊢
  intro v
  let φ := Field.absoluteGaloisGroup.map (algebraMap K (k v))
  have h := congrArg (fun g => TopModuleCat.Hom.hom g x) (restrictionNaturality φ f n)
  let L := (ContinuousCohomology.map (X := res φ.toMonoidHom A) (Y := res φ.toMonoidHom B)
    (ContinuousMonoidHom.id _) ((resFunctor φ.toMonoidHom).map f) n).hom
  exact h.trans ((congrArg L (hx v)).trans L.map_zero)

/-- The actual registered Sha functor on coefficient morphisms. -/
noncomputable def shaMap {K : Type u} [Field K] [NumberField K]
    {E F : WeierstrassCurve.Affine K}
    (f : E.galoisRepresentation ⟶ F.galoisRepresentation) :
    E.tateShafarevich →+ F.tateShafarevich :=
  ((ContinuousCohomology.map (X := E.galoisRepresentation) (Y := F.galoisRepresentation)
    (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) f 1).hom.toAddMonoidHom.comp
      E.tateShafarevich.subtype).codRestrict _ fun x =>
    ⟨mapsLocalZero (K := K) (A := E.galoisRepresentation) (B := F.galoisRepresentation)
       (n := 1) (x := x.val) (fun v : NumberField.InfinitePlace K ↦ v.Completion) f x.property.1,
     mapsLocalZero (K := K) (A := E.galoisRepresentation) (B := F.galoisRepresentation)
       (n := 1) (x := x.val)
       (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) ↦
         v.adicCompletion K) f x.property.2⟩

lemma shaMap_pair {K : Type u} [Field K] [NumberField K]
    {E F : WeierstrassCurve.Affine K}
    (f : E.galoisRepresentation ⟶ F.galoisRepresentation)
    (g : F.galoisRepresentation ⟶ E.galoisRepresentation)
    (hfg : CategoryStruct.comp f g = 𝟙 E.galoisRepresentation + 𝟙 E.galoisRepresentation)
    (x : E.tateShafarevich) :
    shaMap g (shaMap f x) = (2 : ℕ) • x := by
  apply Subtype.ext
  change (ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K))
      g 1).hom
      ((ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K))
        f 1).hom x.val) = (2 : ℕ) • x.val
  have h := (coefficientComp f g 1).trans
    ((congrArg (fun h : E.galoisRepresentation ⟶ E.galoisRepresentation =>
      ContinuousCohomology.map (X := E.galoisRepresentation) (Y := E.galoisRepresentation)
        (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) h 1) hfg).trans
      ((cohomologyMap_add (X := E.galoisRepresentation) (Y := E.galoisRepresentation)
        (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K))
        (𝟙 E.galoisRepresentation) (𝟙 E.galoisRepresentation) 1).trans (by
          rw [ContinuousCohomology.map_id])))
  have hx := congrArg (fun h => TopModuleCat.Hom.hom h x.val) h
  simpa only [TopModuleCat.hom_comp, TopModuleCat.hom_add, TopModuleCat.hom_id,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.id_apply, two_nsmul] using hx

theorem exists_shaMap_kernel_killed_two_of_rep_maps {K : Type u} [Field K] [NumberField K]
    {E F : WeierstrassCurve.Affine K}
    (f : E.galoisRepresentation ⟶ F.galoisRepresentation)
    (g : F.galoisRepresentation ⟶ E.galoisRepresentation)
    (hfg : CategoryStruct.comp f g = 𝟙 E.galoisRepresentation + 𝟙 E.galoisRepresentation) :
    ∃ r : E.tateShafarevich →+ F.tateShafarevich,
      ∀ x : E.tateShafarevich, r x = 0 → (2 : ℕ) • x = 0 := by
  refine ⟨shaMap f, ?_⟩
  intro x hx
  rw [← shaMap_pair f g hfg x, hx, map_zero]

/-- An equivariant additive map on geometric points defines a coefficient morphism. -/
noncomputable def pointMapToGaloisHom {K : Type u} [Field K]
    {E F : WeierstrassCurve.Affine K}
    (f : (E.baseChange (AlgebraicClosure K)).Point →+
      (F.baseChange (AlgebraicClosure K)).Point)
    (hf : ∀ (σ : Field.absoluteGaloisGroup K)
      (P : (E.baseChange (AlgebraicClosure K)).Point),
      f (Point.map (W' := E) σ.toAlgHom P) = Point.map (W' := F) σ.toAlgHom (f P)) :
    E.galoisRepresentation ⟶ F.galoisRepresentation := by
  let A := E.galoisRepresentation
  let B := F.galoisRepresentation
  let ff : A →+ B := f
  have hcomm (σ : Field.absoluteGaloisGroup K) (P : A) :
      ff (A.ρ σ P) = B.ρ σ (ff P) := hf σ P
  let : DiscreteTopology A := ⟨rfl⟩
  let : DiscreteTopology B := ⟨rfl⟩
  exact ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup K))
    (X := A) (Y := B) {
    toContinuousLinearMap := ⟨ff.toIntLinearMap, continuous_of_discreteTopology⟩
    isIntertwining' := fun σ => ContinuousLinearMap.ext (hcomm σ) }

/-- A pair of equivariant geometric maps whose composite doubles points gives
the exact Sha-kernel conclusion required by the two-isogeny leaf. -/
theorem exists_shaMap_kernel_killed_two {K : Type u} [Field K] [NumberField K]
    {E F : WeierstrassCurve.Affine K}
    (f : (E.baseChange (AlgebraicClosure K)).Point →+
      (F.baseChange (AlgebraicClosure K)).Point)
    (g : (F.baseChange (AlgebraicClosure K)).Point →+
      (E.baseChange (AlgebraicClosure K)).Point)
    (hf : ∀ (σ : Field.absoluteGaloisGroup K)
      (P : (E.baseChange (AlgebraicClosure K)).Point),
      f (Point.map (W' := E) σ.toAlgHom P) = Point.map (W' := F) σ.toAlgHom (f P))
    (hg : ∀ (σ : Field.absoluteGaloisGroup K)
      (P : (F.baseChange (AlgebraicClosure K)).Point),
      g (Point.map (W' := F) σ.toAlgHom P) = Point.map (W' := E) σ.toAlgHom (g P))
    (hgf : ∀ P : (E.baseChange (AlgebraicClosure K)).Point, g (f P) = (2 : ℕ) • P) :
    ∃ r : E.tateShafarevich →+ F.tateShafarevich,
      ∀ x : E.tateShafarevich, r x = 0 → (2 : ℕ) • x = 0 := by
  apply exists_shaMap_kernel_killed_two_of_rep_maps
    (pointMapToGaloisHom f hf) (pointMapToGaloisHom g hg)
  ext P
  change g (f P) = P + P
  exact (hgf P).trans (_root_.two_nsmul P)

end BSDIsogenySha

-- Source section: RationalBridge.lean
/- This file follows IsogenyPoints, CMAlgebra, CMPointMaps and IsogenySha
in the combined proof. -/

namespace BSDIsogenyRational

open WeierstrassCurve WeierstrassCurve.Affine
open BSDIsogenyPoints BSDIsogenyCMPoints
open scoped Classical

universe u

lemma curvePointEquiv_symm_some {K : Type u} [Field K] [DecidableEq K]
    {E F : WeierstrassCurve.Affine K} (hEF : E = F)
    {x y : K} (h : F.Nonsingular x y) :
    ∃ h' : E.Nonsingular x y,
      (curvePointEquiv hEF).symm (.some x y h) = .some x y h' := by
  subst F
  exact ⟨h, rfl⟩

/-- The actual geometric Galois action, expressed on the displayed short equation. -/
noncomputable def transportedAction {E : WeierstrassCurve.Affine ℚ}
    {b : AlgebraicClosure ℚ} (hE : E.baseChange (AlgebraicClosure ℚ) = curve b)
    (σ : Field.absoluteGaloisGroup ℚ) : (curve b).Point →+ (curve b).Point :=
  (curvePointEquiv hE).toAddMonoidHom.comp
    ((Point.map (W' := E) σ.toAlgHom).comp
      (curvePointEquiv hE).symm.toAddMonoidHom)

lemma transportedAction_coordinates {E : WeierstrassCurve.Affine ℚ}
    {b : AlgebraicClosure ℚ} (hE : E.baseChange (AlgebraicClosure ℚ) = curve b)
    (σ : Field.absoluteGaloisGroup ℚ) :
    MapsCoordinates σ.toAlgHom.toRingHom (transportedAction hE σ) := by
  intro x y h
  obtain ⟨h₀, hh₀⟩ := curvePointEquiv_symm_some hE h
  change ∃ h', curvePointEquiv hE
      (Point.map (W' := E) σ.toAlgHom ((curvePointEquiv hE).symm (.some x y h))) =
    .some _ _ h'
  rw [hh₀, Point.map_some]
  exact curvePointEquiv_some hE _

theorem exists_shaMap_kernel_killed_two (b : ℚ) (hb : b ≠ 0) :
    ∃ r : (curve (-4 * b)).tateShafarevich →+ (curve b).tateShafarevich,
      ∀ x : (curve (-4 * b)).tateShafarevich, r x = 0 → (2 : ℕ) • x = 0 := by
  classical
  let bA : AlgebraicClosure ℚ := algebraMap ℚ (AlgebraicClosure ℚ) b
  have hbA : bA ≠ 0 := (map_ne_zero (algebraMap ℚ (AlgebraicClosure ℚ))).mpr hb
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ)
    (by decide : 0 < (2 : ℕ))
  let E : WeierstrassCurve.Affine ℚ := curve b
  let F : WeierstrassCurve.Affine ℚ := curve (-4 * b)
  have hE : E.baseChange (AlgebraicClosure ℚ) = curve bA := by
    ext <;> simp [E, bA, curve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hF : F.baseChange (AlgebraicClosure ℚ) = curve (-4 * bA) := by
    ext <;> simp [F, bA, curve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  let eE := curvePointEquiv hE
  let eF := curvePointEquiv hF
  let f : (F.baseChange (AlgebraicClosure ℚ)).Point →+
      (E.baseChange (AlgebraicClosure ℚ)).Point :=
    eE.symm.toAddMonoidHom.comp ((forward bA hbA i hi).comp eF.toAddMonoidHom)
  let g : (E.baseChange (AlgebraicClosure ℚ)).Point →+
      (F.baseChange (AlgebraicClosure ℚ)).Point :=
    eF.symm.toAddMonoidHom.comp ((backward bA hbA i hi).comp eE.toAddMonoidHom)
  let A (σ : Field.absoluteGaloisGroup ℚ) := transportedAction hE σ
  let B (σ : Field.absoluteGaloisGroup ℚ) := transportedAction hF σ
  have hA (σ : Field.absoluteGaloisGroup ℚ) : MapsCoordinates σ.toAlgHom.toRingHom (A σ) :=
    transportedAction_coordinates hE σ
  have hB (σ : Field.absoluteGaloisGroup ℚ) : MapsCoordinates σ.toAlgHom.toRingHom (B σ) :=
    transportedAction_coordinates hF σ
  apply BSDIsogenySha.exists_shaMap_kernel_killed_two f g
  · intro σ P
    apply eE.injective
    have hn := forward_natural bA hbA i hi σ.toAlgHom.toRingHom (A σ) (B σ)
      (hA σ) (hB σ) (eF P)
    change eE (eE.symm (forward bA hbA i hi
        (eF (Point.map (W' := F) σ.toAlgHom P)))) =
      eE (Point.map (W' := E) σ.toAlgHom
        (eE.symm (forward bA hbA i hi (eF P))))
    rw [eE.apply_symm_apply]
    change eE (Point.map (W' := E) σ.toAlgHom
        (eE.symm (forward bA hbA i hi (eF P)))) =
      forward bA hbA i hi
        (eF (Point.map (W' := F) σ.toAlgHom (eF.symm (eF P)))) at hn
    have he := congrArg
      (fun Q : (F.baseChange (AlgebraicClosure ℚ)).Point =>
        forward bA hbA i hi (eF (Point.map (W' := F) σ.toAlgHom Q)))
      (eF.symm_apply_apply P)
    exact (hn.trans he).symm
  · intro σ P
    apply eF.injective
    have hn := backward_natural bA hbA i hi σ.toAlgHom.toRingHom (A σ) (B σ)
      (hA σ) (hB σ) (eE P)
    change eF (eF.symm (backward bA hbA i hi
        (eE (Point.map (W' := E) σ.toAlgHom P)))) =
      eF (Point.map (W' := F) σ.toAlgHom
        (eF.symm (backward bA hbA i hi (eE P))))
    rw [eF.apply_symm_apply]
    change eF (Point.map (W' := F) σ.toAlgHom
        (eF.symm (backward bA hbA i hi (eE P)))) =
      backward bA hbA i hi
        (eE (Point.map (W' := E) σ.toAlgHom (eE.symm (eE P)))) at hn
    have he := congrArg
      (fun Q : (E.baseChange (AlgebraicClosure ℚ)).Point =>
        backward bA hbA i hi (eE (Point.map (W' := E) σ.toAlgHom Q)))
      (eE.symm_apply_apply P)
    exact (hn.trans he).symm
  · intro P
    apply eF.injective
    change eF (eF.symm (backward bA hbA i hi
        (eE (eE.symm (forward bA hbA i hi (eF P)))))) = eF ((2 : ℕ) • P)
    rw [eE.apply_symm_apply, eF.apply_symm_apply]
    exact (backward_forward bA hbA i hi (eF P)).trans (map_nsmul eF 2 P).symm

end BSDIsogenyRational

-- Source section: ProofMain.lean
theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R2.H2 := by
  intro w hw
  have hb : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  have hcast : ((-4 * w : ℤ) : ℚ) = -4 * (w : ℚ) := by push_cast; ring
  dsimp only
  rw [hcast]
  exact BSDIsogenyRational.exists_shaMap_kernel_killed_two (w : ℚ) hb
