import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3

-- Credit: @Oceanswave
/-!
# Plateau of rational 2-power torsion on elliptic curves over ℚ

Proves `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H2` by an elementary 2-power
Nagell-Lutz argument: after reducing `E` via an admissible `VariableChange ℚ` to a short
integral model `W : y² = x³ + A x + B` (`A, B : ℤ`, `4 A³ + 27 B² ≠ 0`), we show that
every affine point `(x, y)` on `W` satisfies `y.den² = x.den³`, that doubling preserves
non-integrality `x.den ≠ 1`, and that every integral 2-power torsion point satisfies
`y² ∣ 4 A³ + 27 B²`. Hence the 2-power torsion subgroup of `W(ℚ)` is finite, which yields
a plateau exponent `b` for `W` and (by injectivity of the `VariableChange` homomorphism)
for `E`.
-/

open scoped Classical

private lemma exists_short_integral_model (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (C : WeierstrassCurve.VariableChange ℚ) (A B : ℤ),
      4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧ C • W = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ := by
  let r₁ : ℚ := -W.b₂ / 12
  let s₁ : ℚ := -W.a₁ / 2
  let t₁ : ℚ := -(W.a₃ + r₁ * W.a₁) / 2
  let C₁ : WeierstrassCurve.VariableChange ℚ := ⟨1, r₁, s₁, t₁⟩
  let W₁ : WeierstrassCurve ℚ := C₁ • W
  have ha1 : W₁.a₁ = 0 := by
    simp only [W₁, WeierstrassCurve.variableChange_a₁, C₁, s₁, inv_one, Units.val_one]
    ring
  have ha2 : W₁.a₂ = 0 := by
    simp only [W₁, WeierstrassCurve.variableChange_a₂, C₁, r₁, s₁, WeierstrassCurve.b₂,
      inv_one, Units.val_one]
    ring
  have ha3 : W₁.a₃ = 0 := by
    simp only [W₁, WeierstrassCurve.variableChange_a₃, C₁, r₁, t₁, inv_one, Units.val_one]
    ring
  let d : ℕ := W₁.a₄.den * W₁.a₆.den
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos W₁.a₄.pos W₁.a₆.pos).ne'
  let C₂ : WeierstrassCurve.VariableChange ℚ := ⟨(Units.mk0 (d : ℚ) hd_ne)⁻¹, 0, 0, 0⟩
  have hu_inv : ((C₂.u⁻¹ : ℚˣ) : ℚ) = (d : ℚ) := by simp [C₂]
  let A : ℤ := (d : ℤ) ^ 3 * (W₁.a₄.num * (W₁.a₆.den : ℤ))
  let B : ℤ := (d : ℤ) ^ 5 * (W₁.a₆.num * (W₁.a₄.den : ℤ))
  have hA : (d : ℚ) ^ 4 * W₁.a₄ = (A : ℚ) := by
    have h4 : (W₁.a₄.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr W₁.a₄.pos.ne'
    rw [← Rat.num_div_den W₁.a₄]
    simp only [A, d]
    push_cast
    field_simp [h4]
  have hB : (d : ℚ) ^ 6 * W₁.a₆ = (B : ℚ) := by
    have h6 : (W₁.a₆.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr W₁.a₆.pos.ne'
    rw [← Rat.num_div_den W₁.a₆]
    simp only [B, d]
    push_cast
    field_simp [h6]
  have heq : (C₂ * C₁) • W = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ := by
    rw [mul_smul]
    change C₂ • W₁ = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ext
    · simp [WeierstrassCurve.variableChange_a₁, C₂, ha1]
    · simp [WeierstrassCurve.variableChange_a₂, C₂, ha1, ha2]
    · simp [WeierstrassCurve.variableChange_a₃, C₂, ha1, ha3]
    · simp only [WeierstrassCurve.variableChange_a₄, hu_inv, C₂, ha1, ha2, ha3]
      simpa using hA
    · simp only [WeierstrassCurve.variableChange_a₆, hu_inv, C₂, ha1, ha2, ha3]
      simpa using hB
  have hΔ : ((C₂ * C₁) • W).Δ ≠ 0 := ((C₂ * C₁) • W).isUnit_Δ.ne_zero
  have hΔ_eq : ((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ)).Δ =
      -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [heq, hΔ_eq] at hΔ
  have hAB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro hzero
    apply hΔ
    have hq : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = 0 := by exact_mod_cast hzero
    rw [hq, mul_zero]
  exact ⟨C₂ * C₁, A, B, hAB, heq⟩

private lemma vc_nonsingular (C : WeierstrassCurve.VariableChange ℚ)
    (W : WeierstrassCurve.Affine ℚ) {x y : ℚ} (h : (C • W).toAffine.Nonsingular x y) :
    W.Nonsingular ((C.u : ℚ) ^ 2 * x + C.r)
      ((C.u : ℚ) ^ 3 * y + (C.u : ℚ) ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  let X := (C.u : ℚ) ^ 2 * x + C.r
  let Y := (C.u : ℚ) ^ 3 * y + (C.u : ℚ) ^ 2 * C.s * x + C.t
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff] at h ⊢
  have hEq : Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y - (X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆) =
      (C.u : ℚ) ^ 6 * (y ^ 2 + (C • W).toAffine.a₁ * x * y + (C • W).toAffine.a₃ * y -
        (x ^ 3 + (C • W).toAffine.a₂ * x ^ 2 + (C • W).toAffine.a₄ * x + (C • W).toAffine.a₆)) := by
    simp only [X, Y, WeierstrassCurve.toAffine, WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃,
      WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₆,
      Units.val_inv_eq_inv_val]
    field_simp [hu]
    ring
  have hY : 2 * Y + W.a₁ * X + W.a₃ =
      (C.u : ℚ) ^ 3 * (2 * y + (C • W).toAffine.a₁ * x + (C • W).toAffine.a₃) := by
    simp only [X, Y, WeierstrassCurve.toAffine, WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₃, Units.val_inv_eq_inv_val]
    field_simp [hu]
    ring
  have hX : W.a₁ * Y - (3 * X ^ 2 + 2 * W.a₂ * X + W.a₄) =
      (C.u : ℚ) ^ 4 * ((C • W).toAffine.a₁ * y -
        (3 * x ^ 2 + 2 * (C • W).toAffine.a₂ * x + (C • W).toAffine.a₄)) -
      (C.u : ℚ) ^ 3 * C.s * (2 * y + (C • W).toAffine.a₁ * x + (C • W).toAffine.a₃) := by
    simp only [X, Y, WeierstrassCurve.toAffine, WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃,
      WeierstrassCurve.variableChange_a₄, Units.val_inv_eq_inv_val]
    field_simp [hu]
    ring
  refine ⟨?_, ?_⟩
  · rw [h.1, sub_self, mul_zero, sub_eq_zero] at hEq
    exact hEq
  · rcases h.2 with hx | hy
    · by_cases hy0 : 2 * y + (C • W).toAffine.a₁ * x + (C • W).toAffine.a₃ = 0
      · left
        rw [hX, hy0, mul_zero, sub_zero]
        exact mul_ne_zero (pow_ne_zero 4 hu) hx
      · right
        rw [hY]
        exact mul_ne_zero (pow_ne_zero 3 hu) hy0
    · right
      rw [hY]
      exact mul_ne_zero (pow_ne_zero 3 hu) hy

private noncomputable def vcHom (C : WeierstrassCurve.VariableChange ℚ)
    (W : WeierstrassCurve.Affine ℚ) : (C • W).toAffine.Point →+ W.Point where
  toFun
    | .zero => 0
    | .some x y h =>
      .some ((C.u : ℚ) ^ 2 * x + C.r) ((C.u : ℚ) ^ 3 * y + (C.u : ℚ) ^ 2 * C.s * x + C.t)
        (vc_nonsingular C W h)
  map_zero' := rfl
  map_add' := by
    have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · simp only [← WeierstrassCurve.Affine.Point.zero_def, zero_add]
    · simp only [← WeierstrassCurve.Affine.Point.zero_def, add_zero]
    · let X₁ := (C.u : ℚ) ^ 2 * x₁ + C.r
      let Y₁ := (C.u : ℚ) ^ 3 * y₁ + (C.u : ℚ) ^ 2 * C.s * x₁ + C.t
      let X₂ := (C.u : ℚ) ^ 2 * x₂ + C.r
      let Y₂ := (C.u : ℚ) ^ 3 * y₂ + (C.u : ℚ) ^ 2 * C.s * x₂ + C.t
      have hnegY : W.negY X₂ Y₂ =
          (C.u : ℚ) ^ 3 * (C • W).toAffine.negY x₂ y₂ + (C.u : ℚ) ^ 2 * C.s * x₂ + C.t := by
        simp only [X₂, Y₂, WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine,
          WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₃,
          Units.val_inv_eq_inv_val]
        field_simp [hu]
        ring
      have hcond : (X₁ = X₂ ∧ Y₁ = W.negY X₂ Y₂) ↔
          (x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂) := by
        constructor
        · rintro ⟨hx, hy⟩
          have hx' : x₁ = x₂ :=
            mul_left_cancel₀ (pow_ne_zero 2 hu) (add_right_cancel
              (show (C.u : ℚ) ^ 2 * x₁ + C.r = (C.u : ℚ) ^ 2 * x₂ + C.r from hx))
          rw [hnegY] at hy
          have hy' : (C.u : ℚ) ^ 3 * y₁ + (C.u : ℚ) ^ 2 * C.s * x₂ + C.t =
              (C.u : ℚ) ^ 3 * (C • W).toAffine.negY x₂ y₂ + (C.u : ℚ) ^ 2 * C.s * x₂ + C.t := by
            simpa only [Y₁, hx'] using hy
          exact ⟨hx', mul_left_cancel₀ (pow_ne_zero 3 hu)
            (add_right_cancel (add_right_cancel hy'))⟩
        · rintro ⟨rfl, hy⟩
          refine ⟨rfl, ?_⟩
          dsimp only [Y₁]
          rw [hnegY, hy]
      by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
      · have hXY := hcond.mpr hxy
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
          WeierstrassCurve.Affine.Point.add_of_Y_eq hXY.1 hXY.2]
      · have hXY : ¬(X₁ = X₂ ∧ Y₁ = W.negY X₂ Y₂) := mt hcond.mp hxy
        rw [WeierstrassCurve.Affine.Point.add_some hxy,
          WeierstrassCurve.Affine.Point.add_some hXY]
        dsimp only
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        have hslope : W.slope X₁ X₂ Y₁ Y₂ =
            (C.u : ℚ) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
          unfold WeierstrassCurve.Affine.slope
          by_cases hx : x₁ = x₂
          · have hX : X₁ = X₂ := by simp only [X₁, X₂, hx]
            have hy : y₁ ≠ (C • W).toAffine.negY x₂ y₂ := fun h ↦ hxy ⟨hx, h⟩
            have hY : Y₁ ≠ W.negY X₂ Y₂ := fun h ↦ hXY ⟨hX, h⟩
            rw [if_pos hX, if_neg hY, if_pos hx, if_neg hy]
            have hy12 : y₁ = y₂ := by
              have he1 := (WeierstrassCurve.Affine.equation_iff x₁ y₁).mp h₁.1
              have he2 := (WeierstrassCurve.Affine.equation_iff x₂ y₂).mp h₂.1
              rw [← hx] at he2
              have hfac : (y₁ - y₂) * (y₁ - (C • W).toAffine.negY x₂ y₂) = 0 := by
                simp only [WeierstrassCurve.Affine.negY, ← hx]
                linear_combination he1 - he2
              exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hy))
            have hden_eq : Y₁ - W.negY X₁ Y₁ =
                (C.u : ℚ) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁) := by
              simp only [X₁, Y₁, WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine,
                WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₃,
                Units.val_inv_eq_inv_val]
              field_simp [hu]
              ring
            have hden_CW : y₁ - (C • W).toAffine.negY x₁ y₁ ≠ 0 := by
              have heq : (C • W).toAffine.negY x₁ y₁ = (C • W).toAffine.negY x₂ y₂ := by
                rw [hx, hy12]
              rw [heq]
              exact sub_ne_zero.mpr hy
            have hden_W : Y₁ - W.negY X₁ Y₁ ≠ 0 :=
              hden_eq ▸ mul_ne_zero (pow_ne_zero 3 hu) hden_CW
            rw [div_eq_iff hden_W]
            have hnum : 3 * X₁ ^ 2 + 2 * W.a₂ * X₁ + W.a₄ - W.a₁ * Y₁ =
                (C.u : ℚ) ^ 4 * (3 * x₁ ^ 2 + 2 * (C • W).toAffine.a₂ * x₁ +
                  (C • W).toAffine.a₄ - (C • W).toAffine.a₁ * y₁) +
                C.s * (Y₁ - W.negY X₁ Y₁) := by
              simp only [X₁, Y₁, WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine,
                WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
                WeierstrassCurve.variableChange_a₄,
                Units.val_inv_eq_inv_val]
              field_simp [hu]
              ring
            rw [hnum, add_mul, hden_eq]
            field_simp [hden_CW]
          · have hX : X₁ ≠ X₂ := fun h ↦ hx (mul_left_cancel₀ (pow_ne_zero 2 hu)
              (add_right_cancel
                (show (C.u : ℚ) ^ 2 * x₁ + C.r = (C.u : ℚ) ^ 2 * x₂ + C.r from h)))
            rw [if_neg hX, if_neg hx]
            have hxsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
            have hXsub : X₁ - X₂ ≠ 0 := sub_ne_zero.mpr hX
            rw [div_eq_iff hXsub]
            simp only [X₁, Y₁, X₂, Y₂]
            field_simp [hxsub]
            ring
        rw [hslope]
        constructor
        · simp only [X₁, X₂, WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine,
            WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
            Units.val_inv_eq_inv_val]
          field_simp [hu]
          ring
        · simp only [X₁, Y₁, X₂, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
            WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine,
            WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
            WeierstrassCurve.variableChange_a₃, Units.val_inv_eq_inv_val]
          field_simp [hu]
          ring

private lemma vcHom_injective (C : WeierstrassCurve.VariableChange ℚ)
    (W : WeierstrassCurve.Affine ℚ) : Function.Injective (vcHom C W) := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · cases h
  · cases h
  · simp only [vcHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      WeierstrassCurve.Affine.Point.some.injEq] at h
    have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (add_right_cancel h.1)
    subst hx
    have hy : y₁ = y₂ :=
      mul_left_cancel₀ (pow_ne_zero 3 hu) (add_right_cancel (add_right_cancel h.2))
    subst hy
    rfl

private abbrev shortW (A B : ℤ) : WeierstrassCurve.Affine ℚ :=
  WeierstrassCurve.toAffine ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩

private lemma short_den_cube (A B : ℤ) {x y : ℚ}
    (h : (shortW A B).Equation x y) :
    ∃ t : ℕ, 0 < t ∧ x.den = t ^ 2 ∧ y.den = t ^ 3 ∧
      y.num ^ 2 = x.num ^ 3 + A * x.num * (t : ℤ) ^ 4 + B * (t : ℤ) ^ 6 := by
  rw [WeierstrassCurve.Affine.equation_iff] at h
  simp only [zero_mul, add_zero] at h
  have hx : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
  have hy : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.pos.ne'
  have hxmul : x * (x.den : ℚ) = x.num := by
    calc x * (x.den : ℚ) = (x.num : ℚ) / (x.den : ℚ) * (x.den : ℚ) := by rw [x.num_div_den]
      _ = x.num := div_mul_cancel₀ _ hx
  have hymul : y * (y.den : ℚ) = y.num := by
    calc y * (y.den : ℚ) = (y.num : ℚ) / (y.den : ℚ) * (y.den : ℚ) := by rw [y.num_div_den]
      _ = y.num := div_mul_cancel₀ _ hy
  let N : ℤ := x.num ^ 3 + A * x.num * (x.den : ℤ) ^ 2 + B * (x.den : ℤ) ^ 3
  have hint : y.num ^ 2 * (x.den : ℤ) ^ 3 = (y.den : ℤ) ^ 2 * N := by
    have hq : ((y.num ^ 2 * (x.den : ℤ) ^ 3 : ℤ) : ℚ) = (((y.den : ℤ) ^ 2 * N : ℤ) : ℚ) := by
      simp only [N]
      push_cast
      rw [← hxmul, ← hymul]
      linear_combination (y.den : ℚ) ^ 2 * (x.den : ℚ) ^ 3 * h
    exact_mod_cast hq
  have habs : y.num.natAbs ^ 2 * x.den ^ 3 = y.den ^ 2 * N.natAbs := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hint
  have hNd : N.natAbs.Coprime x.den := by
    show Int.gcd N (x.den : ℤ) = 1
    have hN_eq : N = (x.den : ℤ) * (A * x.num * (x.den : ℤ) + B * (x.den : ℤ) ^ 2) + x.num ^ 3 := by
      simp only [N]
      ring
    rw [hN_eq, Int.gcd_mul_left_add_left]
    change (x.num ^ 3).natAbs.gcd x.den = 1
    rw [Int.natAbs_pow]
    exact x.reduced.pow_left 3
  have hdvd1 : y.den ^ 2 ∣ x.den ^ 3 :=
    ((y.reduced.symm.pow_left 2).pow_right 2).dvd_mul_left.mp ⟨N.natAbs, habs⟩
  have hdvd2 : x.den ^ 3 ∣ y.den ^ 2 :=
    (hNd.symm.pow_left 3).dvd_mul_right.mp ⟨y.num.natAbs ^ 2, habs.symm.trans (mul_comm _ _)⟩
  have hde : y.den ^ 2 = x.den ^ 3 := Nat.dvd_antisymm hdvd1 hdvd2
  obtain ⟨d₁, t, hcop, hd, he⟩ := Nat.exists_coprime x.den y.den
  set g := x.den.gcd y.den
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ x.pos
  have hmul : g ^ 2 * t ^ 2 = g ^ 2 * (g * d₁ ^ 3) := by
    calc g ^ 2 * t ^ 2 = (t * g) ^ 2 := by ring
      _ = y.den ^ 2 := by rw [← he]
      _ = x.den ^ 3 := hde
      _ = (d₁ * g) ^ 3 := by rw [← hd]
      _ = g ^ 2 * (g * d₁ ^ 3) := by ring
  have hge : t ^ 2 = g * d₁ ^ 3 := Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2) hmul
  have hd1_dvd : d₁ ∣ t ^ 2 := by
    refine ⟨g * d₁ ^ 2, ?_⟩
    rw [hge]
    ring
  have hd1 : d₁ = 1 := by
    have h1 : d₁.gcd (t ^ 2) = 1 := hcop.pow_right 2
    rwa [Nat.gcd_eq_left hd1_dvd] at h1
  have hg : g = t ^ 2 := by simpa [hd1] using hge.symm
  have hxd : x.den = t ^ 2 := by rw [hd, hd1, one_mul, hg]
  have hyd : y.den = t ^ 3 := by
    rw [he, hg]
    ring
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := Nat.eq_zero_of_not_pos h0
    simp only [ht0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hxd
    have := x.pos
    omega
  have hnum : y.num ^ 2 = x.num ^ 3 + A * x.num * (t : ℤ) ^ 4 + B * (t : ℤ) ^ 6 := by
    have ht6 : ((t : ℤ) ^ 6) ≠ 0 := pow_ne_zero 6 (Nat.cast_ne_zero.mpr ht_pos.ne')
    apply mul_left_cancel₀ ht6
    have hint' := hint
    simp only [N, hxd, hyd] at hint'
    push_cast at hint'
    linear_combination hint'
  exact ⟨t, ht_pos, hxd, hyd, hnum⟩

private lemma double_nonintegral (A B : ℤ) {x y : ℚ}
    (h : (shortW A B).Nonsingular x y)
    (hxden : x.den ≠ 1) :
    ∃ (x₂ y₂ : ℚ) (h₂ : (shortW A B).Nonsingular x₂ y₂),
      WeierstrassCurve.Affine.Point.some x y h + WeierstrassCurve.Affine.Point.some x y h =
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ ∧ x₂.den ≠ 1 := by
  let W : WeierstrassCurve.Affine ℚ := shortW A B
  obtain ⟨t, ht_pos, hxd, hyd, hnum⟩ := short_den_cube A B h.1
  have ht1 : 1 < t := by
    by_contra h1
    apply hxden
    have ht_eq1 : t = 1 := by omega
    simpa [ht_eq1] using hxd
  have hy0 : y ≠ 0 := by
    intro h0
    subst h0
    change 1 = t ^ 3 at hyd
    have : 1 < t ^ 3 := by nlinarith
    omega
  have hneg : y ≠ W.negY x y := by
    simp only [W, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
    intro heq
    apply hy0
    linarith
  refine ⟨W.addX x x (W.slope x x y y), W.addY x x y (W.slope x x y y),
    WeierstrassCurve.Affine.nonsingular_add h h (fun hxy ↦ hneg hxy.2),
    WeierstrassCurve.Affine.Point.add_self_of_Y_ne hneg, ?_⟩
  let x₂ := W.addX x x (W.slope x x y y)
  intro hx2den
  have hx2int : (x₂.num : ℚ) = x₂ := (Rat.den_eq_one_iff x₂).mp hx2den
  have hsl : W.slope x x y y = (3 * x ^ 2 + (A : ℚ)) / (2 * y) := by
    rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hneg]
    simp only [W, WeierstrassCurve.Affine.negY]
    ring
  have hx2 : x₂ = ((3 * x ^ 2 + (A : ℚ)) / (2 * y)) ^ 2 - 2 * x := by
    simp only [x₂, hsl, WeierstrassCurve.Affine.addX, W]
    ring
  have ht_q : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ht_pos.ne'
  have hxmul : x * (t : ℚ) ^ 2 = (x.num : ℚ) := by
    have hxdiv : (x.num : ℚ) / (t : ℚ) ^ 2 = x := by
      have := x.num_div_den
      rw [hxd] at this
      exact_mod_cast this
    calc x * (t : ℚ) ^ 2 = (x.num : ℚ) / (t : ℚ) ^ 2 * (t : ℚ) ^ 2 := by rw [hxdiv]
      _ = (x.num : ℚ) := div_mul_cancel₀ _ (pow_ne_zero 2 ht_q)
  have hymul : y * (t : ℚ) ^ 3 = (y.num : ℚ) := by
    have hydiv : (y.num : ℚ) / (t : ℚ) ^ 3 = y := by
      have := y.num_div_den
      rw [hyd] at this
      exact_mod_cast this
    calc y * (t : ℚ) ^ 3 = (y.num : ℚ) / (t : ℚ) ^ 3 * (t : ℚ) ^ 3 := by rw [hydiv]
      _ = (y.num : ℚ) := div_mul_cancel₀ _ (pow_ne_zero 3 ht_q)
  have hnum_q : (y.num : ℚ) ^ 2 = (x.num : ℚ) ^ 3 + (A : ℚ) * (x.num : ℚ) * (t : ℚ) ^ 4 +
      (B : ℚ) * (t : ℚ) ^ 6 := by
    exact_mod_cast hnum
  have hratio : ((3 * x ^ 2 + (A : ℚ)) / (2 * y)) * (2 * (y.num : ℚ) * (t : ℚ)) =
      3 * (x.num : ℚ) ^ 2 + (A : ℚ) * (t : ℚ) ^ 4 := by
    rw [← hymul]
    field_simp [hy0]
    rw [← hxmul]
    ring
  have hsq : ((3 * x ^ 2 + (A : ℚ)) / (2 * y)) ^ 2 * (4 * (y.num : ℚ) ^ 2 * (t : ℚ) ^ 2) =
      (3 * (x.num : ℚ) ^ 2 + (A : ℚ) * (t : ℚ) ^ 4) ^ 2 := by
    linear_combination hratio * (((3 * x ^ 2 + (A : ℚ)) / (2 * y)) *
      (2 * (y.num : ℚ) * (t : ℚ)) + (3 * (x.num : ℚ) ^ 2 + (A : ℚ) * (t : ℚ) ^ 4))
  have hint : x₂.num * (4 * y.num ^ 2 * (t : ℤ) ^ 2) =
      x.num ^ 4 - 2 * A * x.num ^ 2 * (t : ℤ) ^ 4 -
        8 * B * x.num * (t : ℤ) ^ 6 + A ^ 2 * (t : ℤ) ^ 8 := by
    have hq : ((x₂.num * (4 * y.num ^ 2 * (t : ℤ) ^ 2) : ℤ) : ℚ) =
        ((x.num ^ 4 - 2 * A * x.num ^ 2 * (t : ℤ) ^ 4 -
          8 * B * x.num * (t : ℤ) ^ 6 + A ^ 2 * (t : ℤ) ^ 8 : ℤ) : ℚ) := by
      push_cast
      rw [hx2int]
      linear_combination 4 * (y.num : ℚ) ^ 2 * (t : ℚ) ^ 2 * hx2 + hsq -
        8 * (y.num : ℚ) ^ 2 * hxmul - 8 * (x.num : ℚ) * hnum_q
    exact_mod_cast hq
  have ht_dvd_z : (t : ℤ) ∣ x.num ^ 4 :=
    ⟨x₂.num * 4 * y.num ^ 2 * (t : ℤ) + 2 * A * x.num ^ 2 * (t : ℤ) ^ 3 +
      8 * B * x.num * (t : ℤ) ^ 5 - A ^ 2 * (t : ℤ) ^ 7, by linear_combination -hint⟩
  have ht_dvd : t ∣ x.num.natAbs ^ 4 := by
    have := Int.natAbs_dvd_natAbs.mpr ht_dvd_z
    simpa [Int.natAbs_pow] using this
  have hcop : t.Coprime (x.num.natAbs ^ 4) := by
    have hxred : x.num.natAbs.Coprime (t ^ 2) := hxd ▸ x.reduced
    exact (hxred.of_dvd_right ⟨t, sq t⟩).symm.pow_right 4
  have ht_eq : t = 1 := by
    have h1 : t.gcd (x.num.natAbs ^ 4) = 1 := hcop
    rwa [Nat.gcd_eq_left ht_dvd] at h1
  omega

private lemma torsion2_den_eq_one (A B : ℤ) {x y : ℚ}
    (h : (shortW A B).Nonsingular x y)
    {k : ℕ} (hk : (2 ^ k : ℕ) • WeierstrassCurve.Affine.Point.some x y h = 0) :
    x.den = 1 := by
  by_contra hxden
  have hstep : ∀ n : ℕ, ∃ (x' y' : ℚ)
      (h' : (shortW A B).Nonsingular x' y'),
      (2 ^ n : ℕ) • WeierstrassCurve.Affine.Point.some x y h =
        WeierstrassCurve.Affine.Point.some x' y' h' ∧ x'.den ≠ 1 := by
    intro n
    induction n with
    | zero =>
      refine ⟨x, y, h, ?_, hxden⟩
      simp
    | succ n ih =>
      obtain ⟨x', y', h', hpow, hden⟩ := ih
      obtain ⟨x₂, y₂, h₂, hadd, hden₂⟩ := double_nonintegral A B h' hden
      refine ⟨x₂, y₂, h₂, ?_, hden₂⟩
      rw [pow_succ', mul_smul, hpow, two_smul, hadd]
  obtain ⟨x', y', h', hpow, _⟩ := hstep k
  rw [hk] at hpow
  cases hpow

private lemma x_num_bound {A B u v : ℤ} {D : ℕ}
    (hcurve : v ^ 2 = u ^ 3 + A * u + B) (hv_bound : |v| ≤ (D : ℤ)) :
    |u| ≤ |A| + |B| + (D : ℤ) ^ 2 + 1 := by
  set M : ℤ := |A| + |B| + (D : ℤ) ^ 2 + 1
  by_contra hlt
  have hMlt : M < |u| := not_le.mp hlt
  set U := |u|
  have hM1 : 1 ≤ M := by
    simp only [M]
    nlinarith [abs_nonneg A, abs_nonneg B, sq_nonneg (D : ℤ)]
  have hv2 : v ^ 2 ≤ (D : ℤ) ^ 2 := by
    nlinarith [abs_le.mp hv_bound]
  have hub : U ^ 3 ≤ (D : ℤ) ^ 2 + |A| * U + |B| := by
    have h1 : u ^ 3 = v ^ 2 + (-A * u) + (-B) := by linear_combination -hcurve
    have h2 : U ^ 3 = |u ^ 3| := (abs_pow u 3).symm
    have h3a : |v ^ 2 + (-A * u) + (-B)| ≤ |v ^ 2 + (-A * u)| + |-B| := abs_add_le _ _
    have h3b : |v ^ 2 + (-A * u)| ≤ |v ^ 2| + |-A * u| := abs_add_le _ _
    have h3 : |v ^ 2 + (-A * u) + (-B)| ≤ |v ^ 2| + |-A * u| + |-B| := by linarith
    rw [h2, h1]
    rw [abs_of_nonneg (sq_nonneg v), abs_mul, abs_neg, abs_neg] at h3
    linarith
  have hstep1 : U * M < U ^ 2 := by nlinarith
  have hstep2 : U ^ 2 ≤ U ^ 3 := by nlinarith
  have hstep3 : (D : ℤ) ^ 2 + |A| * U + |B| ≤ U * M := by
    simp only [M]
    nlinarith [abs_nonneg A, abs_nonneg B, sq_nonneg (D : ℤ)]
  linarith

private lemma y_num_bound (A B : ℤ) (hAB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {x y : ℚ} (h : (shortW A B).Nonsingular x y) {k : ℕ}
    (hk : (2 ^ k : ℕ) • WeierstrassCurve.Affine.Point.some x y h = 0)
    (hxd : x.den = 1) (hyd : y.den = 1)
    (hcurve : y.num ^ 2 = x.num ^ 3 + A * x.num + B) :
    |y.num| ≤ ((4 * A ^ 3 + 27 * B ^ 2).natAbs : ℤ) := by
  let W : WeierstrassCurve.Affine ℚ := shortW A B
  let D : ℕ := (4 * A ^ 3 + 27 * B ^ 2).natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr hAB
  have hxint : (x.num : ℚ) = x := (Rat.den_eq_one_iff x).mp hxd
  have hyint : (y.num : ℚ) = y := (Rat.den_eq_one_iff y).mp hyd
  by_cases hv0 : y.num = 0
  · simp [hv0]
  · have hy0 : y ≠ 0 := by
      rw [← hyint]
      exact Int.cast_ne_zero.mpr hv0
    have hneg : y ≠ W.negY x y := by
      simp only [W, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
      intro heq
      apply hy0
      linarith
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
      rw [hk0', pow_zero, one_smul] at hk
      cases hk
    have h2k : (2 ^ (k - 1) : ℕ) • (WeierstrassCurve.Affine.Point.some x y h +
        WeierstrassCurve.Affine.Point.some x y h) = 0 := by
      rw [← two_smul ℕ, ← mul_smul, ← pow_succ, Nat.sub_add_cancel hk_pos]
      exact hk
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hneg] at h2k
    let x₂ := W.addX x x (W.slope x x y y)
    have hx2d : x₂.den = 1 := torsion2_den_eq_one A B _ h2k
    have hx2int : (x₂.num : ℚ) = x₂ := (Rat.den_eq_one_iff x₂).mp hx2d
    have hsl : W.slope x x y y = (3 * x ^ 2 + (A : ℚ)) / (2 * y) := by
      rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hneg]
      simp only [W, WeierstrassCurve.Affine.negY]
      ring
    have hx2eq : x₂ = ((3 * x ^ 2 + (A : ℚ)) / (2 * y)) ^ 2 - 2 * x := by
      simp only [x₂, hsl, WeierstrassCurve.Affine.addX, W]
      ring
    have hdvd_sq : y.num ^ 2 ∣ (3 * x.num ^ 2 + A) ^ 2 := by
      refine ⟨4 * (x₂.num + 2 * x.num), ?_⟩
      have hq : (((3 * x.num ^ 2 + A) ^ 2 : ℤ) : ℚ) =
          ((y.num ^ 2 * (4 * (x₂.num + 2 * x.num)) : ℤ) : ℚ) := by
        push_cast
        rw [hxint, hyint, hx2int, hx2eq]
        field_simp [hy0]
        ring
      exact_mod_cast hq
    have hdvd_c : y.num ^ 2 ∣ x.num ^ 3 + A * x.num + B := ⟨1, by rw [mul_one, hcurve]⟩
    have hdvd_D : y.num ^ 2 ∣ 4 * A ^ 3 + 27 * B ^ 2 := by
      rw [show 4 * A ^ 3 + 27 * B ^ 2 = (3 * x.num ^ 2 + 4 * A) * (3 * x.num ^ 2 + A) ^ 2 -
        27 * (x.num ^ 3 + A * x.num - B) * (x.num ^ 3 + A * x.num + B) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right hdvd_sq _) (dvd_mul_of_dvd_right hdvd_c _)
    have hnat2 : y.num.natAbs ^ 2 ∣ D := by
      simpa [D, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvd_D
    have hnat_dvd : y.num.natAbs ∣ D :=
      dvd_trans ⟨y.num.natAbs, sq _⟩ hnat2
    have hle : y.num.natAbs ≤ D := Nat.le_of_dvd hD_pos hnat_dvd
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hle

private lemma torsion2_plateau_short (A B : ℤ) (hAB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ b : ℕ, ∀ x : (shortW A B).Point,
      (2 ^ (b + 1) : ℕ) • x = 0 → (2 ^ b : ℕ) • x = 0 := by
  let W : WeierstrassCurve.Affine ℚ := shortW A B
  let T₂ : Set W.Point := {P | ∃ k : ℕ, (2 ^ k : ℕ) • P = 0}
  let D : ℕ := (4 * A ^ 3 + 27 * B ^ 2).natAbs
  let M : ℤ := |A| + |B| + (D : ℤ) ^ 2 + 1
  let box : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-(D : ℤ)) (D : ℤ)
  let coord : W.Point → ℤ × ℤ
    | .zero => (0, 0)
    | .some x y _ => (x.num, y.num)
  have hsub : coord '' (T₂ \ {0}) ⊆ (box : Set (ℤ × ℤ)) := by
    rintro _ ⟨P, ⟨⟨k, hk⟩, hP0⟩, rfl⟩
    cases P with
    | zero => exact (hP0 rfl).elim
    | some x y h =>
      have hxd : x.den = 1 := torsion2_den_eq_one A B h hk
      obtain ⟨t, _, hxt, hyt, hnum⟩ := short_den_cube A B h.1
      have ht1 : t = 1 := by
        have : t ^ 2 = 1 := hxt.symm.trans hxd
        nlinarith
      have hyd : y.den = 1 := by simpa [ht1] using hyt
      have hcurve : y.num ^ 2 = x.num ^ 3 + A * x.num + B := by simpa [ht1] using hnum
      have hv_bound : |y.num| ≤ (D : ℤ) := y_num_bound A B hAB h hk hxd hyd hcurve
      have hu_bound : |x.num| ≤ M := x_num_bound hcurve hv_bound
      simp only [coord, box, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
      exact ⟨abs_le.mp hu_bound, abs_le.mp hv_bound⟩
  have hinj : Set.InjOn coord (T₂ \ {0}) := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) hP₁ (_ | ⟨x₂, y₂, h₂⟩) hP₂ heq
    · exact (hP₁.2 rfl).elim
    · exact (hP₁.2 rfl).elim
    · exact (hP₂.2 rfl).elim
    · obtain ⟨k₁, hk₁⟩ := hP₁.1
      obtain ⟨k₂, hk₂⟩ := hP₂.1
      have hxd₁ := torsion2_den_eq_one A B h₁ hk₁
      have hxd₂ := torsion2_den_eq_one A B h₂ hk₂
      obtain ⟨t₁, _, hxt₁, hyt₁, _⟩ := short_den_cube A B h₁.1
      obtain ⟨t₂, _, hxt₂, hyt₂, _⟩ := short_den_cube A B h₂.1
      have ht₁ : t₁ = 1 := by
        have : t₁ ^ 2 = 1 := hxt₁.symm.trans hxd₁
        nlinarith
      have ht₂ : t₂ = 1 := by
        have : t₂ ^ 2 = 1 := hxt₂.symm.trans hxd₂
        nlinarith
      have hyd₁ : y₁.den = 1 := by simpa [ht₁] using hyt₁
      have hyd₂ : y₂.den = 1 := by simpa [ht₂] using hyt₂
      simp only [coord, Prod.mk.injEq] at heq
      have hx : x₁ = x₂ := by
        rw [← (Rat.den_eq_one_iff x₁).mp hxd₁, ← (Rat.den_eq_one_iff x₂).mp hxd₂, heq.1]
      have hy : y₁ = y₂ := by
        rw [← (Rat.den_eq_one_iff y₁).mp hyd₁, ← (Rat.den_eq_one_iff y₂).mp hyd₂, heq.2]
      subst hx
      subst hy
      rfl
  have hfin_diff : (T₂ \ {0}).Finite :=
    Set.Finite.of_finite_image ((Finset.finite_toSet box).subset hsub) hinj
  have hfin : T₂.Finite :=
    (hfin_diff.union (Set.finite_singleton 0)).subset fun P hP ↦ by
      by_cases h0 : P = 0
      · exact Or.inr h0
      · exact Or.inl ⟨hP, h0⟩
  let b : ℕ := hfin.toFinset.sup fun P ↦ if h : P ∈ T₂ then Classical.choose h else 0
  refine ⟨b, fun P hP ↦ ?_⟩
  have hmem : P ∈ T₂ := ⟨b + 1, hP⟩
  have hle : Classical.choose hmem ≤ b := by
    have hsup := Finset.le_sup (f := fun Q ↦ if h : Q ∈ T₂ then Classical.choose h else 0)
      (hfin.mem_toFinset.mpr hmem)
    simpa [hmem] using hsup
  have hchoose : (2 ^ Classical.choose hmem : ℕ) • P = 0 := Classical.choose_spec hmem
  rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hchoose]
  exact nsmul_zero _

private lemma plateau_of_eq {E W : WeierstrassCurve.Affine ℚ}
    {C : WeierstrassCurve.VariableChange ℚ} (hE : E = (C⁻¹ • W).toAffine)
    (hW : ∃ b : ℕ, ∀ y : W.Point, (2 ^ (b + 1) : ℕ) • y = 0 → (2 ^ b : ℕ) • y = 0) :
    ∃ b : ℕ, ∀ x : E.Point, (2 ^ (b + 1) : ℕ) • x = 0 → (2 ^ b : ℕ) • x = 0 := by
  subst hE
  obtain ⟨b, hb⟩ := hW
  refine ⟨b, fun x hx ↦ vcHom_injective C⁻¹ W ?_⟩
  rw [map_nsmul, map_zero]
  apply hb
  rw [← map_nsmul, hx, map_zero]

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3.H2 := by
  intro E _
  obtain ⟨C, A, B, hAB, heq⟩ := exists_short_integral_model E
  have hE : E = (C⁻¹ • (shortW A B)).toAffine := by
    change E = (C⁻¹ • (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ)).toAffine
    rw [← heq, inv_smul_smul]
  exact plateau_of_eq hE (torsion2_plateau_short A B hAB)
