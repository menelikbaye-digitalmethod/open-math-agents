import OMAStatements.S_mo_361253

/-
Crux. For every ℓ : ℕ with ℓ = 5 or ℓ = 7, every elliptic Weierstrass
curve E over ℚ, and every affine point P on E of additive order ℓ,
there are t : ℚ and an admissible change of variables C over ℚ such that
C • E has coefficients (1 - c, -b, -b, 0, 0), where (b,c) is (t,t)
for ℓ = 5 and (t²(t - 1),t(t - 1)) for ℓ = 7.
-/

namespace OMA.Mo361253

open WeierstrassCurve WeierstrassCurve.Affine

private def tate (b c : ℚ) : WeierstrassCurve ℚ :=
  ⟨1 - c, -b, -b, 0, 0⟩

private def family (ℓ : ℕ) (t : ℚ) : WeierstrassCurve ℚ :=
  if ℓ = 5 then tate t t else tate (t ^ 2 * (t - 1)) (t * (t - 1))

private def vcX (C : VariableChange ℚ) (x : ℚ) : ℚ :=
  (C.u : ℚ) ^ 2 * x + C.r

private def vcY (C : VariableChange ℚ) (x y : ℚ) : ℚ :=
  (C.u : ℚ) ^ 3 * y + (C.u : ℚ) ^ 2 * C.s * x + C.t

private theorem vc_nonsingular (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (C : VariableChange ℚ) {x y : ℚ}
    (h : (C • E).toAffine.Nonsingular x y) :
    E.toAffine.Nonsingular (vcX C x) (vcY C x y) := by
  have hh := h.1
  rw [equation_iff, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val] at hh
  apply equation_iff_nonsingular.mp
  rw [equation_iff, vcX, vcY]
  linear_combination (norm := (field_simp [Units.ne_zero C.u] <;> ring))
    (C.u : ℚ) ^ 6 * hh

private theorem vc_x_eq (C : VariableChange ℚ) (x z : ℚ) :
    vcX C x = vcX C z ↔ x = z := by
  unfold vcX
  rw [add_left_inj, mul_right_inj' (pow_ne_zero _ (Units.ne_zero C.u))]

private theorem vc_neg (E : WeierstrassCurve ℚ) (C : VariableChange ℚ)
    (x y : ℚ) : E.toAffine.negY (vcX C x) (vcY C x y) =
      vcY C x ((C • E).toAffine.negY x y) := by
  simp only [negY, vcX, vcY, variableChange_a₁, variableChange_a₃,
    Units.val_inv_eq_inv_val]
  field_simp [Units.ne_zero C.u] <;> ring

private theorem vc_y_eq (C : VariableChange ℚ) (x y z : ℚ) :
    vcY C x y = vcY C x z ↔ y = z := by
  unfold vcY
  rw [add_left_inj, add_left_inj, mul_right_inj' (pow_ne_zero _ (Units.ne_zero C.u))]

private theorem vc_slope (E : WeierstrassCurve ℚ) (C : VariableChange ℚ)
    {x₁ x₂ y₁ y₂ : ℚ}
    (h₁ : (C • E).toAffine.Equation x₁ y₁) (h₂ : (C • E).toAffine.Equation x₂ y₂)
    (h : ¬ (x₁ = x₂ ∧ y₁ = (C • E).toAffine.negY x₂ y₂)) :
    E.toAffine.slope (vcX C x₁) (vcX C x₂) (vcY C x₁ y₁) (vcY C x₂ y₂) =
      (C.u : ℚ) * (C • E).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : ℚ) ≠ 0 := Units.ne_zero C.u
  by_cases hx : x₁ = x₂
  · subst x₂
    have hy : y₁ ≠ (C • E).toAffine.negY x₁ y₂ := fun he => h ⟨rfl, he⟩
    have he := Y_eq_of_Y_ne h₁ h₂ rfl hy
    subst y₂
    have hy' : vcY C x₁ y₁ ≠ E.toAffine.negY (vcX C x₁) (vcY C x₁ y₁) := by
      rw [vc_neg, ne_eq, vc_y_eq]
      exact hy
    have hd : y₁ - (C • E).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    rw [slope_of_Y_ne rfl hy', slope_of_Y_ne rfl hy, vc_neg]
    have hden :
        vcY C x₁ y₁ - vcY C x₁ ((C • E).toAffine.negY x₁ y₁) =
        (C.u : ℚ) ^ 3 * (y₁ - (C • E).toAffine.negY x₁ y₁) := by
      simp only [vcY]
      ring
    rw [hden]
    have hnum :
        3 * vcX C x₁ ^ 2 + 2 * E.a₂ * vcX C x₁ + E.a₄ - E.a₁ * vcY C x₁ y₁ =
        (C.u : ℚ) ^ 4 *
          (3 * x₁ ^ 2 + 2 * (C • E).a₂ * x₁ + (C • E).a₄ - (C • E).a₁ * y₁) +
        C.s * ((C.u : ℚ) ^ 3 * (y₁ - (C • E).toAffine.negY x₁ y₁)) := by
      simp only [negY, vcX, vcY, variableChange_a₁, variableChange_a₂,
        variableChange_a₃, variableChange_a₄, Units.val_inv_eq_inv_val]
      field_simp [hu] <;> ring
    rw [hnum]
    field_simp [hu, hd] <;> ring
  · rw [slope_of_X_ne (fun he => hx ((vc_x_eq C _ _).mp he)), slope_of_X_ne hx]
    have hd :
        vcX C x₁ - vcX C x₂ = (C.u : ℚ) ^ 2 * (x₁ - x₂) := by
      simp only [vcX]
      ring
    rw [hd]
    simp only [vcY]
    field_simp [hu, sub_ne_zero.mpr hx] <;> ring

private theorem vc_addX (E : WeierstrassCurve ℚ) (C : VariableChange ℚ)
    (x₁ x₂ l : ℚ) :
    E.toAffine.addX (vcX C x₁) (vcX C x₂) ((C.u : ℚ) * l + C.s) =
      vcX C ((C • E).toAffine.addX x₁ x₂ l) := by
  simp only [addX, vcX, variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp [Units.ne_zero C.u] <;> ring

private theorem vc_addY (E : WeierstrassCurve ℚ) (C : VariableChange ℚ)
    (x₁ x₂ y₁ l : ℚ) :
    E.toAffine.addY (vcX C x₁) (vcX C x₂) (vcY C x₁ y₁) ((C.u : ℚ) * l + C.s) =
      vcY C ((C • E).toAffine.addX x₁ x₂ l) ((C • E).toAffine.addY x₁ x₂ y₁ l) := by
  simp only [addY, negAddY, vc_addX]
  have hh :
      ((C.u : ℚ) * l + C.s) * (vcX C ((C • E).toAffine.addX x₁ x₂ l) - vcX C x₁)
        + vcY C x₁ y₁ =
      vcY C ((C • E).toAffine.addX x₁ x₂ l)
        (l * ((C • E).toAffine.addX x₁ x₂ l - x₁) + y₁) := by
    simp only [vcX, vcY]
    ring
  rw [hh, vc_neg]

private def vcPoint (E : WeierstrassCurve ℚ) [E.IsElliptic] (C : VariableChange ℚ) :
    (C • E).toAffine.Point → E.toAffine.Point
  | .zero => .zero
  | .some x y h => .some (vcX C x) (vcY C x y) (vc_nonsingular E C h)

private def vcHom (E : WeierstrassCurve ℚ) [E.IsElliptic] (C : VariableChange ℚ) :
    (C • E).toAffine.Point →+ E.toAffine.Point where
  toFun := vcPoint E C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · exact (zero_add _).symm
    · exact (add_zero _).symm
    · have hx : vcX C x₁ = vcX C x₂ ∧
          vcY C x₁ y₁ = E.toAffine.negY (vcX C x₂) (vcY C x₂ y₂) ↔
          x₁ = x₂ ∧ y₁ = (C • E).toAffine.negY x₂ y₂ := by
        rw [vc_x_eq, vc_neg]
        constructor
        · rintro ⟨rfl, hy⟩
          exact ⟨rfl, (vc_y_eq C _ _ _).mp hy⟩
        · rintro ⟨rfl, hy⟩
          exact ⟨rfl, (vc_y_eq C _ _ _).mpr hy⟩
      by_cases h : x₁ = x₂ ∧ y₁ = (C • E).toAffine.negY x₂ y₂
      · rw [Point.add_of_Y_eq h.1 h.2]
        change 0 = Point.some _ _ (vc_nonsingular E C h₁) +
          Point.some _ _ (vc_nonsingular E C h₂)
        exact (Point.add_of_Y_eq (hx.mpr h).1 (hx.mpr h).2).symm
      · rw [Point.add_some h]
        simp only [vcPoint]
        rw [Point.add_some (fun he => h (hx.mp he)), Point.some.injEq, vc_slope E C h₁.1 h₂.1 h]
        exact ⟨(vc_addX E C _ _ _).symm, (vc_addY E C _ _ _ _).symm⟩

private theorem vcHom_injective (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (C : VariableChange ℚ) : Function.Injective (vcHom E C) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · cases h
  · cases h
  · change Point.some _ _ (vc_nonsingular E C h₁) =
      Point.some _ _ (vc_nonsingular E C h₂) at h
    rw [Point.some.injEq, vc_x_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [vc_y_eq] at h
    subst y₂
    rfl

private theorem nonzero_multiple {G : Type*} [AddMonoid G] {P : G} {ℓ : ℕ}
    (hP : addOrderOf P = ℓ) {n : ℕ} (hn : 0 < n) (hlt : n < ℓ) :
    n • P ≠ 0 := by
  intro h
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
  rw [hP] at hd
  exact (Nat.not_le.mpr hlt) (Nat.le_of_dvd hn hd)

private theorem some_coordinates {W : WeierstrassCurve ℚ} {x y x' y' : ℚ}
    {h : W.toAffine.Nonsingular x y} (hx : x = x') (hy : y = y') :
    ∃ h' : W.toAffine.Nonsingular x' y',
      Point.some x y h = Point.some x' y' h' := by
  subst x'
  subst y'
  exact ⟨h, rfl⟩

private theorem double_origin {W : WeierstrassCurve ℚ}
    (h₄ : W.a₄ = 0) (h₃ : W.a₃ ≠ 0)
    (h : W.toAffine.Nonsingular 0 0) :
    ∃ h' : W.toAffine.Nonsingular (-W.a₂) (W.a₁ * W.a₂ - W.a₃),
      Point.some 0 0 h + Point.some 0 0 h = Point.some _ _ h' := by
  have hy : (0 : ℚ) ≠ W.toAffine.negY 0 0 := by
    simpa [ne_comm] using h₃
  have hs : W.toAffine.slope 0 0 0 0 = 0 := by
    rw [slope_of_Y_ne rfl hy]
    simp [h₄]
  rw [Point.add_self_of_Y_ne hy]
  apply some_coordinates
  · simp [hs]
  · simp [addY, hs]

private theorem origin_order_change (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (C : VariableChange ℚ) {h : (C • E).toAffine.Nonsingular 0 0}
    {h' : E.toAffine.Nonsingular C.r C.t} :
    addOrderOf (Point.some 0 0 h) = addOrderOf (Point.some C.r C.t h') := by
  have he : vcHom E C (Point.some 0 0 h) = Point.some C.r C.t h' := by
    change Point.some (vcX C 0) (vcY C 0 0) _ = Point.some C.r C.t h'
    simp [Point.some.injEq, vcX, vcY]
  rw [← he, addOrderOf_injective _ (vcHom_injective E C)]

private theorem tate_at_origin (ℓ : ℕ) (hℓ : 4 < ℓ)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point)
    (hP : addOrderOf P = ℓ) :
    ∃ (b c : ℚ) (C : VariableChange ℚ), C • E = tate b c ∧ b ≠ 0 ∧
      ∃ h : (tate b c).toAffine.Nonsingular 0 0, addOrderOf (Point.some 0 0 h) = ℓ := by
  cases P with
  | zero =>
    change addOrderOf (0 : E.toAffine.Point) = ℓ at hP
    simp at hP
    omega
  | some x y h =>
    have hy : y ≠ E.toAffine.negY x y := by
      intro hn
      apply nonzero_multiple hP (n := 2) (by decide) (by omega)
      rw [two_nsmul, Point.add_self_of_Y_eq hn]
    let B := E.a₃ + x * E.a₁ + 2 * y
    have hB : B ≠ 0 := by
      intro hz
      apply hy
      dsimp [B] at hz
      simp only [negY]
      linarith
    let s := (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / B
    let C₀ : VariableChange ℚ := ⟨1, x, s, y⟩
    let V := C₀ • E
    have h₃ : V.a₃ ≠ 0 := by
      simpa [V, C₀, variableChange_a₃, B] using hB
    have h₄ : V.a₄ = 0 := by
      simp only [V, C₀, variableChange_a₄, inv_one, Units.val_one, one_pow, one_mul, s]
      field_simp [hB]
      dsimp [B]
      ring
    have h₆ : V.a₆ = 0 := by
      have he := (equation_iff _ _).mp h.1
      simp only [V, C₀, variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul]
      linear_combination -he
    have h₀ : V.toAffine.Nonsingular 0 0 := nonsingular_zero.mpr ⟨h₆, Or.inl h₃⟩
    let Q := Point.some 0 0 h₀
    have hQ : addOrderOf Q = ℓ := (origin_order_change E C₀).trans hP
    have h₂ : V.a₂ ≠ 0 := by
      intro hz
      obtain ⟨h', hh⟩ := double_origin h₄ h₃ h₀
      have hneg : Q + Q = -Q := by
        rw [hh, Point.neg_some, Point.some.injEq]
        simp [hz]
      apply nonzero_multiple hQ (n := 3) (by decide) (by omega)
      calc
        (3 : ℕ) • Q = (Q + Q) + Q := by abel
        _ = 0 := by rw [hneg, neg_add_cancel]
    let u := V.a₃ / V.a₂
    have hu : u ≠ 0 := div_ne_zero h₃ h₂
    let D : VariableChange ℚ := ⟨Units.mk0 u hu, 0, 0, 0⟩
    let W := D • V
    have hWa₃ : W.a₃ = u⁻¹ ^ 3 * V.a₃ := by
      simp [W, D, variableChange_a₃, Units.val_inv_eq_inv_val]
    have hWa₂ : W.a₂ = W.a₃ := by
      rw [hWa₃]
      simp only [W, D, variableChange_a₂, Units.val_inv_eq_inv_val, Units.val_mk0,
        zero_mul, mul_zero, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
      dsimp [u]
      field_simp [h₂, h₃]
    have hWa₃ne : W.a₃ ≠ 0 := by
      rw [hWa₃]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu)) h₃
    have hWa₆ : W.a₆ = 0 := by
      simp [W, D, variableChange_a₆, h₆]
    have hWa₄ : W.a₄ = 0 := by
      simp [W, D, variableChange_a₄, h₄]
    let b := -W.a₃
    let c := 1 - W.a₁
    have hW : W = tate b c := by
      ext <;> simp [tate, b, c, hWa₂, hWa₄, hWa₆]
    have hR : W.toAffine.Nonsingular 0 0 :=
      nonsingular_zero.mpr ⟨hWa₆, Or.inl hWa₃ne⟩
    have hRorder : addOrderOf (Point.some 0 0 hR) = ℓ :=
      (origin_order_change V D).trans hQ
    refine ⟨b, c, D * C₀, ?_, neg_ne_zero.mpr hWa₃ne, ?_⟩
    · rw [mul_smul]
      exact hW
    · rw [← hW]
      exact ⟨hR, hRorder⟩

private theorem tate_multiples (b c : ℚ) (hb : b ≠ 0)
    (h : (tate b c).toAffine.Nonsingular 0 0) :
    let P := Point.some 0 0 h
    (∃ h₂ : (tate b c).toAffine.Nonsingular b (b * c),
      (2 : ℕ) • P = Point.some b (b * c) h₂) ∧
    (∃ h₃ : (tate b c).toAffine.Nonsingular c (b - c),
      (3 : ℕ) • P = Point.some c (b - c) h₃) := by
  dsimp only
  have ha₃ : (tate b c).a₃ ≠ 0 := neg_ne_zero.mpr hb
  obtain ⟨h₂, he₂⟩ := double_origin (W := tate b c) rfl ha₃ h
  have hx : -(tate b c).a₂ = b := neg_neg _
  have hy : (tate b c).a₁ * (tate b c).a₂ - (tate b c).a₃ = b * c := by
    simp only [tate]
    ring
  obtain ⟨h₂', he₂'⟩ := some_coordinates (h := h₂) hx hy
  have htwo : (2 : ℕ) • Point.some 0 0 h = Point.some b (b * c) h₂' := by
    rw [two_nsmul, he₂, he₂']
  refine ⟨⟨h₂', htwo⟩, ?_⟩
  have hne : (0 : ℚ) ≠ b := Ne.symm hb
  have hs : (tate b c).toAffine.slope 0 b 0 (b * c) = c := by
    rw [slope_of_X_ne hne]
    field_simp [hb] <;> ring
  rw [show (3 : ℕ) = 1 + 2 by decide, add_nsmul, one_nsmul, htwo,
    Point.add_of_X_ne hne]
  apply some_coordinates
  · simp only [addX]
    rw [hs]
    simp only [tate]
    ring
  · simp only [addY, addX, negAddY, negY]
    rw [hs]
    simp only [tate]
    ring

private theorem tate_normal_form (ℓ : ℕ) (hℓ : ℓ = 5 ∨ ℓ = 7)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point)
    (hP : addOrderOf P = ℓ) :
    ∃ (t : ℚ) (C : VariableChange ℚ), C • E = family ℓ t := by
  obtain ⟨b, c, C, hC, hb, h, hQ⟩ :=
    tate_at_origin ℓ (by rcases hℓ with rfl | rfl <;> decide) E P hP
  obtain ⟨⟨h₂, he₂⟩, ⟨h₃, he₃⟩⟩ := tate_multiples b c hb h
  let Q := Point.some 0 0 h
  have hzero : ℓ • Q = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (hQ ▸ dvd_refl ℓ)
  rcases hℓ with rfl | rfl
  · have hsum : (2 : ℕ) • Q + (3 : ℕ) • Q = 0 := by rwa [← add_nsmul]
    have he : (2 : ℕ) • Q = -((3 : ℕ) • Q) := eq_neg_of_add_eq_zero_left hsum
    change (2 : ℕ) • Point.some 0 0 h = -((3 : ℕ) • Point.some 0 0 h) at he
    rw [he₂, he₃, Point.neg_some, Point.some.injEq] at he
    exact ⟨b, C, by simpa [family, ← he.1] using hC⟩
  · have hc : c ≠ 0 := by
      intro hz
      have hn : (3 : ℕ) • Q = -Q := by
        change (3 : ℕ) • Point.some 0 0 h = -Point.some 0 0 h
        rw [he₃, Point.neg_some, Point.some.injEq]
        simp [hz, tate]
      apply nonzero_multiple hQ (n := 4) (by decide) (by decide)
      rw [show (4 : ℕ) = 1 + 3 by decide, add_nsmul, one_nsmul, hn, add_neg_cancel]
    let t := b / c
    have htc : t * c = b := div_mul_cancel₀ _ hc
    have hsum : (4 : ℕ) • Q + (3 : ℕ) • Q = 0 := by rwa [← add_nsmul]
    have he : (4 : ℕ) • Q = -((3 : ℕ) • Q) := eq_neg_of_add_eq_zero_left hsum
    have hne : (0 : ℚ) ≠ c := Ne.symm hc
    have hs : (tate b c).toAffine.slope 0 c 0 (b - c) = t - 1 := by
      rw [slope_of_X_ne hne]
      dsimp [t]
      field_simp [hc]
      <;> ring
    rw [show (4 : ℕ) = 1 + 3 by decide, add_nsmul, one_nsmul] at he
    change Point.some 0 0 h + (3 : ℕ) • Point.some 0 0 h =
      -((3 : ℕ) • Point.some 0 0 h) at he
    rw [he₃, Point.add_of_X_ne hne, Point.neg_some, Point.some.injEq] at he
    have hc' : c = t * (t - 1) := by
      have hx := he.1
      simp only [addX] at hx
      rw [hs] at hx
      simp only [tate] at hx
      linear_combination -hx - htc
    have hb' : b = t ^ 2 * (t - 1) := by
      rw [← htc, hc']
      ring
    exact ⟨t, C, by simpa [family, ← hb', ← hc'] using hC⟩

private theorem prime_cast_ne_zero {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hne : p ≠ ℓ) : (ℓ : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff ℓ p).mp h
  exact hne ((Nat.dvd_prime_two_le hℓ hp.two_le).mp hd)

private theorem trace_congruence (p ℓ : ℕ) [hp : Fact p.Prime]
    (hℓ : ℓ = 5 ∨ ℓ = 7) (hne : p ≠ ℓ) (s : ZMod p)
    (hs : (if ℓ = 5 then s ^ 2 + s - 1 else s ^ 3 + s ^ 2 - 2 * s - 1) = 0) :
    ((p : ℤ) ≡ 1 [ZMOD (ℓ : ℤ)] ∨ (p : ℤ) ≡ -1 [ZMOD (ℓ : ℤ)]) := by
  have hprime : ℓ.Prime := by rcases hℓ with rfl | rfl <;> decide
  letI : Fact ℓ.Prime := ⟨hprime⟩
  let K := AlgebraicClosure (ZMod p)
  let a : K := algebraMap (ZMod p) K s
  letI : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have ha : (if ℓ = 5 then a ^ 2 + a - 1 else a ^ 3 + a ^ 2 - 2 * a - 1) = 0 := by
    rcases hℓ with rfl | rfl
    all_goals simpa [a, map_ofNat] using congrArg (algebraMap (ZMod p) K) hs
  have hℓK : (ℓ : K) ≠ 0 := by
    intro h
    apply prime_cast_ne_zero hp.out hprime hne
    apply (algebraMap (ZMod p) K).injective
    simpa using h
  let f : Polynomial K := Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + 1
  have hf : f.degree ≠ 0 := by
    have hf' : f.degree = 2 := by
      dsimp [f]
      compute_degree!
    rw [hf']
    decide
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root f hf
  have hq : z ^ 2 - a * z + 1 = 0 := by
    simpa [f, Polynomial.IsRoot] using hz
  have hq₀ : z ≠ 0 := by
    intro h
    simp [h] at hq
  have hzprim : z ^ ℓ = 1 ∧ z ≠ 1 := by
    rcases hℓ with rfl | rfl
    · change a ^ 2 + a - 1 = 0 at ha
      have hcycl : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 := by
        linear_combination (z ^ 2 + (a + 1) * z + 1) * hq + z ^ 2 * ha
      refine ⟨by linear_combination (z - 1) * hcycl, ?_⟩
      intro hz1
      rw [hz1] at hcycl
      apply hℓK
      norm_num at hcycl ⊢
      exact hcycl
    · norm_num at ha
      have hcycl : z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 := by
        linear_combination
          (z ^ 4 + (a + 1) * z ^ 3 + (a ^ 2 + a) * z ^ 2 + (a + 1) * z + 1) * hq +
            z ^ 3 * ha
      refine ⟨by linear_combination (z - 1) * hcycl, ?_⟩
      intro hz1
      rw [hz1] at hcycl
      apply hℓK
      norm_num at hcycl ⊢
      exact hcycl
  have hap : a ^ p = a := by
    dsimp [a]
    rw [← map_pow, ZMod.pow_card]
  have hqp : (z ^ p) ^ 2 - a * z ^ p + 1 = 0 := by
    have h := congrArg (frobenius K p) hq
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, frobenius_def, hap] using h
  have hprod : (z ^ p - z) * (z ^ p * z - 1) = 0 := by
    linear_combination z * hqp - z ^ p * hq
  let u : Kˣ := Units.mk0 z hq₀
  have ho : orderOf u = ℓ := by
    apply orderOf_eq_prime
    · apply Units.ext
      simpa [u] using hzprim.1
    · intro h
      apply hzprim.2
      exact congrArg (fun x : Kˣ => (x : K)) h
  rcases mul_eq_zero.mp hprod with hpos | hneg
  · have he : u ^ (p : ℤ) = u ^ (1 : ℤ) := by
      rw [zpow_natCast, zpow_one]
      apply Units.ext
      simpa [u] using sub_eq_zero.mp hpos
    exact Or.inl (by simpa only [ho] using zpow_eq_zpow_iff_modEq.mp he)
  · have hz' : z ^ p = z⁻¹ := by
      calc
        z ^ p = (z ^ p * z) * z⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hq₀, mul_one]
        _ = z⁻¹ := by rw [sub_eq_zero.mp hneg, one_mul]
    have he : u ^ (p : ℤ) = u ^ (-1 : ℤ) := by
      rw [zpow_natCast, zpow_neg_one]
      apply Units.ext
      simpa [u, Units.val_inv_eq_inv_val] using hz'
    exact Or.inr (by simpa only [ho] using zpow_eq_zpow_iff_modEq.mp he)

private theorem residue_congruence (p ℓ : ℕ) [hp : Fact p.Prime]
    (hℓ : ℓ = 5 ∨ ℓ = 7) (hne : p ≠ ℓ) (x : ZMod p)
    (hx : (if ℓ = 5 then x ^ 2 - 11 * x - 1 else x ^ 3 - 8 * x ^ 2 + 5 * x + 1) = 0) :
    ((p : ℤ) ≡ 1 [ZMOD (ℓ : ℤ)] ∨ (p : ℤ) ≡ -1 [ZMOD (ℓ : ℤ)]) := by
  rcases hℓ with rfl | rfl
  · have h5 : (5 : ZMod p) ≠ 0 := prime_cast_ne_zero hp.out (by decide : Nat.Prime 5) hne
    change x ^ 2 - 11 * x - 1 = 0 at hx
    let s := (x - 8) / 5
    have hscale : (5 : ZMod p) * s = x - 8 := by
      dsimp [s]
      field_simp [h5] <;> ring
    apply trace_congruence p 5 (Or.inl rfl) hne s
    change s ^ 2 + s - 1 = 0
    refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 h5)
    calc
      (5 : ZMod p) ^ 2 * (s ^ 2 + s - 1) =
        (5 * s) ^ 2 + 5 * (5 * s) - 25 := by ring
      _ = 0 := by rw [hscale]; linear_combination hx
  · have h7 : (7 : ZMod p) ≠ 0 := prime_cast_ne_zero hp.out (by decide : Nat.Prime 7) hne
    simp only [if_neg (by decide : 7 ≠ 5)] at hx
    let s := (-2 * x ^ 2 + 13 * x - 1) / 7
    have hscale : (7 : ZMod p) * s = -2 * x ^ 2 + 13 * x - 1 := by
      dsimp [s]
      field_simp [h7] <;> ring
    apply trace_congruence p 7 (Or.inr rfl) hne s
    simp only [if_neg (by decide : 7 ≠ 5)]
    refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 3 h7)
    calc
      (7 : ZMod p) ^ 3 * (s ^ 3 + s ^ 2 - 2 * s - 1) =
        (7 * s) ^ 3 + 7 * (7 * s) ^ 2 - 98 * (7 * s) - 343 := by ring
      _ = 0 := by
        rw [hscale]
        linear_combination (-8 * x ^ 3 + 92 * x ^ 2 - 222 * x - 239) * hx

private def integralFamily {R : Type*} [CommRing R] (ℓ : ℕ) (m n : R) :
    WeierstrassCurve R :=
  if ℓ = 5 then ⟨n - m, -m * n, -m * n ^ 2, 0, 0⟩
  else ⟨n ^ 2 - m * (m - n), -m ^ 2 * (m - n) * n, -m ^ 2 * (m - n) * n ^ 3, 0, 0⟩

private def cuspFactor {R : Type*} [CommRing R] (ℓ : ℕ) (m n : R) : R :=
  if ℓ = 5 then m * n else m * n * (m - n)

private def residueFactor {R : Type*} [CommRing R] (ℓ : ℕ) (m n : R) : R :=
  if ℓ = 5 then m ^ 2 - 11 * m * n - n ^ 2
  else m ^ 3 - 8 * m ^ 2 * n + 5 * m * n ^ 2 + n ^ 3

private theorem integralFamily_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ℓ : ℕ) (m n : R) :
    (integralFamily ℓ m n).map f = integralFamily ℓ (f m) (f n) := by
  by_cases h : ℓ = 5 <;> simp [integralFamily, h, WeierstrassCurve.map]

private theorem cuspFactor_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ℓ : ℕ) (m n : R) :
    f (cuspFactor ℓ m n) = cuspFactor ℓ (f m) (f n) := by
  by_cases h : ℓ = 5 <;> simp [cuspFactor, h]

private theorem residueFactor_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ℓ : ℕ) (m n : R) :
    f (residueFactor ℓ m n) = residueFactor ℓ (f m) (f n) := by
  by_cases h : ℓ = 5 <;> simp [residueFactor, h, map_ofNat]

private theorem integralFamily_Δ (ℓ : ℕ) (hℓ : ℓ = 5 ∨ ℓ = 7) (m n : ℤ) :
    (integralFamily ℓ m n).Δ = (cuspFactor ℓ m n) ^ ℓ * residueFactor ℓ m n := by
  rcases hℓ with rfl | rfl <;>
    norm_num [integralFamily, cuspFactor, residueFactor, Δ, b₂, b₄, b₆, b₈] <;> ring

private theorem integralFamily_change (ℓ : ℕ) (hℓ : ℓ = 5 ∨ ℓ = 7) (m n : ℤ)
    (hn : (n : ℚ) ≠ 0) :
    ∃ C : VariableChange ℚ,
      C • family ℓ ((m : ℚ) / (n : ℚ)) =
        (integralFamily ℓ m n).map (Int.castRingHom ℚ) := by
  rcases hℓ with rfl | rfl
  · refine ⟨⟨Units.mk0 (n : ℚ)⁻¹ (inv_ne_zero hn), 0, 0, 0⟩, ?_⟩
    ext <;> simp [family, integralFamily, tate, variableChange_a₁, variableChange_a₂,
      variableChange_a₃, variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val] <;>
      push_cast <;> field_simp [hn] <;> ring
  · refine ⟨⟨Units.mk0 ((n : ℚ) ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero _ hn)), 0, 0, 0⟩, ?_⟩
    ext <;> simp [family, integralFamily, tate, variableChange_a₁, variableChange_a₂,
      variableChange_a₃, variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val] <;>
      push_cast <;> field_simp [hn] <;> ring

private theorem cusp_c₄_ne_zero {K : Type*} [Field K] (ℓ : ℕ)
    (hℓ : ℓ = 5 ∨ ℓ = 7) (m n : K)
    (hmn : ¬ (m = 0 ∧ n = 0)) (hc : cuspFactor ℓ m n = 0) :
    (integralFamily ℓ m n).c₄ ≠ 0 := by
  have h₁ : m = 0 → n ≠ 0 := fun hm hn => hmn ⟨hm, hn⟩
  have h₂ : n = 0 → m ≠ 0 := fun hn hm => hmn ⟨hm, hn⟩
  rcases hℓ with rfl | rfl
  · change m * n = 0 at hc
    rcases mul_eq_zero.mp hc with hm | hn
    · simp [integralFamily, c₄, b₂, b₄, hm, h₁ hm]
    · simp [integralFamily, c₄, b₂, b₄, hn, h₂ hn]
  · simp only [cuspFactor, if_neg (by decide : 7 ≠ 5), mul_eq_zero, sub_eq_zero] at hc
    rcases hc with (hm | hn) | he
    · simp [integralFamily, c₄, b₂, b₄, hm, h₁ hm]
    · simp [integralFamily, c₄, b₂, b₄, hn, h₂ hn]
    · subst m
      have hn : n ≠ 0 := fun hn => hmn ⟨hn, hn⟩
      simp [integralFamily, c₄, b₂, b₄, hn]

private theorem homogeneous_residue (p ℓ : ℕ) [Fact p.Prime]
    (hℓ : ℓ = 5 ∨ ℓ = 7) (hne : p ≠ ℓ) (m n : ZMod p)
    (hmn : ¬ (m = 0 ∧ n = 0)) (hr : residueFactor ℓ m n = 0) :
    ((p : ℤ) ≡ 1 [ZMOD (ℓ : ℤ)] ∨ (p : ℤ) ≡ -1 [ZMOD (ℓ : ℤ)]) := by
  have hn : n ≠ 0 := by
    intro hn
    have hm : m ≠ 0 := fun hm => hmn ⟨hm, hn⟩
    rcases hℓ with rfl | rfl <;> simp [residueFactor, hn, hm] at hr
  let x := m / n
  have hx : x * n = m := div_mul_cancel₀ _ hn
  apply residue_congruence p ℓ hℓ hne x
  rcases hℓ with rfl | rfl
  · change x ^ 2 - 11 * x - 1 = 0
    refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hn)
    calc
      n ^ 2 * (x ^ 2 - 11 * x - 1) = residueFactor 5 (x * n) n := by
        simp [residueFactor]
        ring
      _ = 0 := by rw [hx, hr]
  · simp only [if_neg (by decide : 7 ≠ 5)]
    refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 3 hn)
    calc
      n ^ 3 * (x ^ 3 - 8 * x ^ 2 + 5 * x + 1) = residueFactor 7 (x * n) n := by
        simp only [residueFactor, if_neg (by decide : 7 ≠ 5)]
        ring
      _ = 0 := by rw [hx, hr]

private theorem num_not_dvd {p : ℕ} (hp : p.Prime) (q : ℚ) (hd : p ∣ q.den) :
    ¬ (p : ℤ) ∣ q.num := by
  intro h
  have hg := Nat.dvd_gcd (Int.natCast_dvd.mp h) hd
  rw [q.reduced.gcd_eq_one] at hg
  exact hp.not_dvd_one hg

private theorem exponent_of_fraction (p ℓ : ℕ) [hp : Fact p.Prime]
    (q : ℚ) (N A D : ℤ) (hA : A ≠ 0) (hD : ¬ (p : ℤ) ∣ D)
    (hunit : (p : ℤ) ∣ A → ¬ (p : ℤ) ∣ N)
    (hfrac : q = (N : ℚ) ^ 3 / ((A : ℚ) ^ ℓ * (D : ℚ)))
    (hd : p ∣ q.den) : ℓ ∣ q.den.factorization p := by
  have hD₀ : D ≠ 0 := fun h => hD (h ▸ dvd_zero _)
  have hAq : (A : ℚ) ≠ 0 := by exact_mod_cast hA
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD₀
  have hNq : (N : ℚ) ≠ 0 := by
    intro h
    have hq : q = 0 := by simp [hfrac, h]
    exact hp.out.not_dvd_one (by simpa [hq] using hd)
  have hvq : padicValRat p q = -(q.den.factorization p : ℤ) := by
    rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd (num_not_dvd hp.out q hd),
      Nat.factorization_def _ hp.out]
    simp
  have hv :
      padicValRat p q = 3 * (padicValInt p N : ℤ) - (ℓ : ℤ) * (padicValInt p A : ℤ) := by
    rw [hfrac, padicValRat.div (pow_ne_zero 3 hNq) (mul_ne_zero (pow_ne_zero ℓ hAq) hDq),
      padicValRat.mul (pow_ne_zero ℓ hAq) hDq, padicValRat.pow, padicValRat.pow,
      padicValRat.of_int, padicValRat.of_int, padicValRat.of_int,
      padicValInt.eq_zero_of_not_dvd hD]
    simp
  by_cases ha : (p : ℤ) ∣ A
  · have he : (q.den.factorization p : ℤ) = (ℓ : ℤ) * (padicValInt p A : ℤ) := by
      rw [padicValInt.eq_zero_of_not_dvd (hunit ha), Nat.cast_zero, mul_zero,
        zero_sub, hvq, neg_inj] at hv
      exact hv
    exact ⟨padicValInt p A, by exact_mod_cast he⟩
  · rw [padicValInt.eq_zero_of_not_dvd ha, Nat.cast_zero, mul_zero, sub_zero, hvq] at hv
    have he : q.den.factorization p = 0 := by omega
    rw [he]
    exact dvd_zero _

private theorem family_denominator (ℓ : ℕ) (hℓ : ℓ = 5 ∨ ℓ = 7) (t : ℚ)
    [(family ℓ t).IsElliptic] (p : ℕ) (hp : p.Prime) (hne : p ≠ ℓ)
    (hd : p ∣ (family ℓ t).j.den)
    (he : ¬ ℓ ∣ (family ℓ t).j.den.factorization p) :
    ((p : ℤ) ≡ 1 [ZMOD (ℓ : ℤ)] ∨ (p : ℤ) ≡ -1 [ZMOD (ℓ : ℤ)]) := by
  letI : Fact p.Prime := ⟨hp⟩
  let m : ℤ := t.num
  let n : ℤ := t.den
  let I := integralFamily ℓ m n
  let W := I.map (Int.castRingHom ℚ)
  let A := cuspFactor ℓ m n
  let D := residueFactor ℓ m n
  have hn : (n : ℚ) ≠ 0 := by
    dsimp [n]
    exact_mod_cast t.den_ne_zero
  have ht : t = (m : ℚ) / (n : ℚ) := by simpa [m, n] using t.num_div_den.symm
  obtain ⟨C, hC⟩ := integralFamily_change ℓ hℓ m n hn
  rw [← ht] at hC
  have hW : W.IsElliptic := by
    change ((integralFamily ℓ m n).map (Int.castRingHom ℚ)).IsElliptic
    rw [← hC]
    infer_instance
  have hj : W.j = (family ℓ t).j := by
    simpa only [hC] using variableChange_j (family ℓ t) C
  have hΔ : W.Δ = (A : ℚ) ^ ℓ * (D : ℚ) := by
    have hm := map_Δ (W := I) (Int.castRingHom ℚ)
    rw [integralFamily_Δ ℓ hℓ] at hm
    simpa [W, A, D] using hm
  have hA : A ≠ 0 := by
    intro h
    apply W.isUnit_Δ.ne_zero
    rw [hΔ, h]
    rcases hℓ with rfl | rfl <;> simp
  have hc₄ : W.c₄ = (I.c₄ : ℚ) := map_c₄ (W := I) (Int.castRingHom ℚ)
  have hfrac : (family ℓ t).j = (I.c₄ : ℚ) ^ 3 / ((A : ℚ) ^ ℓ * (D : ℚ)) := by
    rw [← hj, WeierstrassCurve.j, Units.val_inv_eq_inv_val, coe_Δ', hΔ, hc₄,
      div_eq_mul_inv, mul_comm]
  have hmn : ¬ ((m : ZMod p) = 0 ∧ (n : ZMod p) = 0) := by
    rintro ⟨hm, hn⟩
    have hnd : p ∣ t.den :=
      Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp hn)
    exact num_not_dvd hp t hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp hm)
  by_contra h
  have hD : ¬ (p : ℤ) ∣ D := by
    intro hDiv
    apply h
    apply homogeneous_residue p ℓ hℓ hne (m : ZMod p) (n : ZMod p) hmn
    have hh : (Int.castRingHom (ZMod p)) D = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd D p).mpr hDiv
    simpa only [D, residueFactor_map, Int.coe_castRingHom] using hh
  apply he
  apply exponent_of_fraction p ℓ _ I.c₄ A D hA hD _ hfrac hd
  intro hDiv hNum
  have hAm : (Int.castRingHom (ZMod p)) A = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mpr hDiv
  have hc : cuspFactor ℓ (m : ZMod p) (n : ZMod p) = 0 := by
    simpa only [A, cuspFactor_map, Int.coe_castRingHom] using hAm
  apply cusp_c₄_ne_zero ℓ hℓ (m : ZMod p) (n : ZMod p) hmn hc
  have hh : (Int.castRingHom (ZMod p)) I.c₄ = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd I.c₄ p).mpr hNum
  rw [← map_c₄, integralFamily_map] at hh
  exact hh

end OMA.Mo361253

open WeierstrassCurve OMA.Mo361253 in
theorem OMA.solution : type_of% @OMA.S_mo_361253.main := by
  intro ℓ hℓ E hE ⟨P, hP⟩ p hp hne _ hd he
  obtain ⟨t, C, hC⟩ := tate_normal_form ℓ hℓ E P hP
  haveI : (family ℓ t).IsElliptic := hC ▸ (inferInstance : (C • E).IsElliptic)
  have hj : (family ℓ t).j = E.j := by
    simpa only [hC] using variableChange_j E C
  exact family_denominator ℓ hℓ t p hp hne (hj.symm ▸ hd) (hj.symm ▸ he)
