import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R1

-- Step EllipticCurveRank.RatEllipticCurve.unbounded_rank_conjecture.R1.H2: hypothesis H2 of reduction EllipticCurveRank.RatEllipticCurve.unbounded_rank_conjecture.R1
-- Credit: @sonyafarmer54-art
--
-- Every elliptic curve over the rationals has a reduced short model with integer coefficients
-- and an isomorphic group of points. The file transports points along an admissible change of
-- variables (x, y) -> (u^2 x + r, u^3 y + u^2 s x + t): the equation, negation, the slope of
-- chords and tangents and the addition formulas are compatible with it, so the map on points is
-- an additive bijection and the ranks agree. The change of variables is chosen in two parts:
-- completing the square and the cube gives y^2 = x^3 + a x + b with rational a, b, and scaling
-- by u clears denominators and then divides out p^4 | a, p^6 | b by descent.

open WeierstrassCurve WeierstrassCurve.Affine

/-- The curve `W` is obtained from the curve `W'` by the admissible change of variables
`(x, y) ↦ (u ^ 2 * x + r, u ^ 3 * y + u ^ 2 * s * x + t)`: these are the usual formulas for the
coefficients, solved for the coefficients of `W`. -/
def OMA.EcRel (W W' : Affine ℚ) (u r s t : ℚ) : Prop :=
  W.a₁ = u * W'.a₁ - 2 * s ∧
  W.a₂ = u ^ 2 * W'.a₂ + s * W.a₁ - 3 * r + s ^ 2 ∧
  W.a₃ = u ^ 3 * W'.a₃ - r * W.a₁ - 2 * t ∧
  W.a₄ = u ^ 4 * W'.a₄ + s * W.a₃ - 2 * r * W.a₂ + (t + r * s) * W.a₁ - 3 * r ^ 2 + 2 * s * t ∧
  W.a₆ = u ^ 6 * W'.a₆ - r * W.a₄ - r ^ 2 * W.a₂ - r ^ 3 + t * W.a₃ + t ^ 2 + r * t * W.a₁

/-- The change of variables carries the equation of `W'` to the equation of `W`. -/
theorem OMA.ec_equation {W W' : Affine ℚ} {u r s t : ℚ} (hu : u ≠ 0)
    (h : OMA.EcRel W W' u r s t) (x y : ℚ) :
    W.Equation (u ^ 2 * x + r) (u ^ 3 * y + u ^ 2 * s * x + t) ↔ W'.Equation x y := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := h
  rw [equation_iff', equation_iff']
  have key : (u ^ 3 * y + u ^ 2 * s * x + t) ^ 2
      + W.a₁ * (u ^ 2 * x + r) * (u ^ 3 * y + u ^ 2 * s * x + t)
      + W.a₃ * (u ^ 3 * y + u ^ 2 * s * x + t)
      - ((u ^ 2 * x + r) ^ 3 + W.a₂ * (u ^ 2 * x + r) ^ 2 + W.a₄ * (u ^ 2 * x + r) + W.a₆)
      = u ^ 6 * (y ^ 2 + W'.a₁ * x * y + W'.a₃ * y
          - (x ^ 3 + W'.a₂ * x ^ 2 + W'.a₄ * x + W'.a₆)) := by
    rw [h6, h4, h3, h2, h1]
    ring
  rw [key, mul_eq_zero]
  exact ⟨fun h0 => h0.resolve_left (pow_ne_zero 6 hu), Or.inr⟩

/-- The change of variables commutes with negation. -/
theorem OMA.ec_negY {W W' : Affine ℚ} {u r s t : ℚ} (h : OMA.EcRel W W' u r s t) (x y : ℚ) :
    W.negY (u ^ 2 * x + r) (u ^ 3 * y + u ^ 2 * s * x + t)
      = u ^ 3 * W'.negY x y + u ^ 2 * s * x + t := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := h
  simp only [negY]
  rw [h3, h1]
  ring

/-- Slopes of chords and tangents transform by `ℓ ↦ u * ℓ + s`. -/
theorem OMA.ec_slope {W W' : Affine ℚ} {u r s t : ℚ} (hu : u ≠ 0)
    (h : OMA.EcRel W W' u r s t) {x₁ x₂ y₁ y₂ : ℚ} (e₁ : W'.Equation x₁ y₁)
    (e₂ : W'.Equation x₂ y₂) (hxy : ¬(x₁ = x₂ ∧ y₁ = W'.negY x₂ y₂)) :
    W.slope (u ^ 2 * x₁ + r) (u ^ 2 * x₂ + r) (u ^ 3 * y₁ + u ^ 2 * s * x₁ + t)
        (u ^ 3 * y₂ + u ^ 2 * s * x₂ + t)
      = u * W'.slope x₁ x₂ y₁ y₂ + s := by
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W'.negY x₂ y₂ := fun hy => hxy ⟨hx, hy⟩
    have hyy : y₁ = y₂ := Y_eq_of_Y_ne e₁ e₂ hx hy
    subst hx
    subst hyy
    have hD : y₁ - W'.negY x₁ y₁ ≠ 0 := sub_ne_zero.2 hy
    have hy' : u ^ 3 * y₁ + u ^ 2 * s * x₁ + t
        ≠ W.negY (u ^ 2 * x₁ + r) (u ^ 3 * y₁ + u ^ 2 * s * x₁ + t) := by
      rw [OMA.ec_negY h]
      intro h0
      have h3 : u ^ 3 * (y₁ - W'.negY x₁ y₁) = 0 := by linear_combination h0
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact pow_ne_zero 3 hu h4
      · exact hD h4
    rw [slope_of_Y_ne rfl hy', slope_of_Y_ne rfl hy, OMA.ec_negY h]
    have hD' : u ^ 3 * y₁ + u ^ 2 * s * x₁ + t - (u ^ 3 * W'.negY x₁ y₁ + u ^ 2 * s * x₁ + t)
        = u ^ 3 * (y₁ - W'.negY x₁ y₁) := by ring
    rw [hD']
    obtain ⟨D, hDdef⟩ : ∃ D : ℚ, D = y₁ - W'.negY x₁ y₁ := ⟨_, rfl⟩
    rw [← hDdef] at hD ⊢
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 3 hu) hD)]
    have e0 : (3 * x₁ ^ 2 + 2 * W'.a₂ * x₁ + W'.a₄ - W'.a₁ * y₁) / D * D
        = 3 * x₁ ^ 2 + 2 * W'.a₂ * x₁ + W'.a₄ - W'.a₁ * y₁ := by
      field_simp
    have e : (u * ((3 * x₁ ^ 2 + 2 * W'.a₂ * x₁ + W'.a₄ - W'.a₁ * y₁) / D) + s) * (u ^ 3 * D)
        = u ^ 4 * ((3 * x₁ ^ 2 + 2 * W'.a₂ * x₁ + W'.a₄ - W'.a₁ * y₁) / D * D)
          + s * u ^ 3 * D := by
      ring
    rw [e, e0, hDdef]
    obtain ⟨h1, h2, h3, h4, h6⟩ := h
    rw [h4, h3, h2, h1]
    simp only [negY]
    ring
  · have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
    have hx' : u ^ 2 * x₁ + r ≠ u ^ 2 * x₂ + r := by
      intro h0
      have h3 : u ^ 2 * (x₁ - x₂) = 0 := by linear_combination h0
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact pow_ne_zero 2 hu h4
      · exact hd h4
    rw [slope_of_X_ne hx', slope_of_X_ne hx]
    have e : u ^ 2 * x₁ + r - (u ^ 2 * x₂ + r) = u ^ 2 * (x₁ - x₂) := by ring
    rw [e]
    field_simp
    ring

/-- The `x`-coordinate of a sum transforms like an `x`-coordinate. -/
theorem OMA.ec_addX {W W' : Affine ℚ} {u r s t : ℚ} (h : OMA.EcRel W W' u r s t)
    (x₁ x₂ ℓ : ℚ) :
    W.addX (u ^ 2 * x₁ + r) (u ^ 2 * x₂ + r) (u * ℓ + s) = u ^ 2 * W'.addX x₁ x₂ ℓ + r := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := h
  simp only [addX]
  rw [h2, h1]
  ring

/-- The `y`-coordinate of a sum transforms like a `y`-coordinate. -/
theorem OMA.ec_addY {W W' : Affine ℚ} {u r s t : ℚ} (h : OMA.EcRel W W' u r s t)
    (x₁ x₂ y₁ ℓ : ℚ) :
    W.addY (u ^ 2 * x₁ + r) (u ^ 2 * x₂ + r) (u ^ 3 * y₁ + u ^ 2 * s * x₁ + t) (u * ℓ + s)
      = u ^ 3 * W'.addY x₁ x₂ y₁ ℓ + u ^ 2 * s * W'.addX x₁ x₂ ℓ + t := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := h
  simp only [addY, negAddY, negY, addX]
  rw [h3, h2, h1]
  ring

/-- The map on points induced by the change of variables. -/
def OMA.ecMap {W W' : Affine ℚ} [W.IsElliptic] [W'.IsElliptic] {u r s t : ℚ} (hu : u ≠ 0)
    (h : OMA.EcRel W W' u r s t) : W'.Point → W.Point
  | .zero => .zero
  | .some x y hxy => .some (u ^ 2 * x + r) (u ^ 3 * y + u ^ 2 * s * x + t)
      (equation_iff_nonsingular.1
        ((OMA.ec_equation hu h x y).2 (equation_iff_nonsingular.2 hxy)))

theorem OMA.ecMap_zero {W W' : Affine ℚ} [W.IsElliptic] [W'.IsElliptic] {u r s t : ℚ}
    (hu : u ≠ 0) (h : OMA.EcRel W W' u r s t) : OMA.ecMap hu h 0 = 0 :=
  rfl

theorem OMA.ecMap_some {W W' : Affine ℚ} [W.IsElliptic] [W'.IsElliptic] {u r s t : ℚ}
    (hu : u ≠ 0) (h : OMA.EcRel W W' u r s t) (x y : ℚ) (hxy : W'.Nonsingular x y) :
    OMA.ecMap hu h (Point.some x y hxy)
      = Point.some (u ^ 2 * x + r) (u ^ 3 * y + u ^ 2 * s * x + t)
        (equation_iff_nonsingular.1
          ((OMA.ec_equation hu h x y).2 (equation_iff_nonsingular.2 hxy))) :=
  rfl

/-- The map on points is additive. -/
theorem OMA.ecMap_add {W W' : Affine ℚ} [W.IsElliptic] [W'.IsElliptic] {u r s t : ℚ}
    (hu : u ≠ 0) (h : OMA.EcRel W W' u r s t) (P Q : W'.Point) :
    OMA.ecMap hu h (P + Q) = OMA.ecMap hu h P + OMA.ecMap hu h Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change OMA.ecMap hu h (0 + Q) = 0 + OMA.ecMap hu h Q
    rw [zero_add, zero_add]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · change OMA.ecMap hu h (Point.some x₁ y₁ h₁ + 0) = OMA.ecMap hu h (Point.some x₁ y₁ h₁) + 0
    rw [add_zero, add_zero]
  rw [OMA.ecMap_some, OMA.ecMap_some]
  by_cases hxy : x₁ = x₂ ∧ y₁ = W'.negY x₂ y₂
  · obtain ⟨hx, hy⟩ := hxy
    rw [Point.add_of_Y_eq hx hy, OMA.ecMap_zero]
    have hx' : u ^ 2 * x₁ + r = u ^ 2 * x₂ + r := by rw [hx]
    have hy' : u ^ 3 * y₁ + u ^ 2 * s * x₁ + t
        = W.negY (u ^ 2 * x₂ + r) (u ^ 3 * y₂ + u ^ 2 * s * x₂ + t) := by
      rw [OMA.ec_negY h, ← hy, hx]
    rw [Point.add_of_Y_eq hx' hy']
  · have hxy' : ¬(u ^ 2 * x₁ + r = u ^ 2 * x₂ + r ∧ u ^ 3 * y₁ + u ^ 2 * s * x₁ + t
        = W.negY (u ^ 2 * x₂ + r) (u ^ 3 * y₂ + u ^ 2 * s * x₂ + t)) := by
      rintro ⟨hx, hy⟩
      apply hxy
      have h3 : u ^ 2 * (x₁ - x₂) = 0 := by linear_combination hx
      have hx0 : x₁ = x₂ := by
        rcases mul_eq_zero.1 h3 with h4 | h4
        · exact absurd h4 (pow_ne_zero 2 hu)
        · exact sub_eq_zero.1 h4
      refine ⟨hx0, ?_⟩
      rw [OMA.ec_negY h, hx0] at hy
      have h5 : u ^ 3 * (y₁ - W'.negY x₂ y₂) = 0 := by linear_combination hy
      rcases mul_eq_zero.1 h5 with h4 | h4
      · exact absurd h4 (pow_ne_zero 3 hu)
      · exact sub_eq_zero.1 h4
    rw [Point.add_some hxy, Point.add_some hxy', OMA.ecMap_some]
    simp only [Point.some.injEq]
    rw [OMA.ec_slope hu h (equation_iff_nonsingular.2 h₁) (equation_iff_nonsingular.2 h₂) hxy,
      OMA.ec_addX h, OMA.ec_addY h]
    exact ⟨rfl, rfl⟩

/-- The two groups of points are isomorphic, so they have the same rank. -/
theorem OMA.ec_finrank {W W' : Affine ℚ} [W.IsElliptic] [W'.IsElliptic] {u r s t : ℚ}
    (hu : u ≠ 0) (h : OMA.EcRel W W' u r s t) :
    Module.finrank ℤ W'.Point = Module.finrank ℤ W.Point := by
  obtain ⟨f, hf⟩ : ∃ f : W'.Point →+ W.Point, ∀ P, f P = OMA.ecMap hu h P :=
    ⟨AddMonoidHom.mk' (OMA.ecMap hu h) (OMA.ecMap_add hu h), fun _ => rfl⟩
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    rcases P with _ | ⟨x, y, hxy⟩
    · rfl
    · rw [hf, OMA.ecMap_some] at hP
      exact absurd hP (Point.some_ne_zero _)
  have hsurj : Function.Surjective f := by
    intro Q
    rcases Q with _ | ⟨X, Y, hXY⟩
    · exact ⟨0, by rw [hf]; rfl⟩
    · have hX : u ^ 2 * ((X - r) / u ^ 2) + r = X := by
        field_simp
        ring
      have hY : u ^ 3 * ((Y - s * (X - r) - t) / u ^ 3) + u ^ 2 * s * ((X - r) / u ^ 2) + t
          = Y := by
        field_simp
        ring
      have he : W'.Equation ((X - r) / u ^ 2) ((Y - s * (X - r) - t) / u ^ 3) := by
        rw [← OMA.ec_equation hu h, hX, hY]
        exact equation_iff_nonsingular.2 hXY
      refine ⟨Point.some _ _ (equation_iff_nonsingular.1 he), ?_⟩
      rw [hf, OMA.ecMap_some]
      simp only [Point.some.injEq]
      exact ⟨hX, hY⟩
  exact (AddEquiv.ofBijective f ⟨hinj, hsurj⟩).toIntLinearEquiv.finrank_eq

/-- Descent: fourth and sixth powers of primes can be divided out of a pair of integers that
are not both zero until the pair is reduced. -/
theorem OMA.ec_descent : ∀ n : ℕ, ∀ A B : ℤ, A.natAbs + B.natAbs = n → ¬(A = 0 ∧ B = 0) →
    ∃ (c : ℕ) (A' B' : ℤ), 0 < c ∧ A = (c : ℤ) ^ 4 * A' ∧ B = (c : ℤ) ^ 6 * B' ∧
      ∀ p : ℕ, p.Prime → ¬(((p : ℤ) ^ 4 ∣ A') ∧ ((p : ℤ) ^ 6 ∣ B')) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A B hn h0
    by_cases hred : ∀ p : ℕ, p.Prime → ¬(((p : ℤ) ^ 4 ∣ A) ∧ ((p : ℤ) ^ 6 ∣ B))
    · exact ⟨1, A, B, one_pos, by simp, by simp, hred⟩
    · push Not at hred
      obtain ⟨p, hp, ⟨A₁, hA⟩, ⟨B₁, hB⟩⟩ := hred
      have h0' : ¬(A₁ = 0 ∧ B₁ = 0) := by
        rintro ⟨rfl, rfl⟩
        exact h0 ⟨by rw [hA, mul_zero], by rw [hB, mul_zero]⟩
      have h4 : 2 ≤ p ^ 4 := le_trans hp.two_le (Nat.le_self_pow (by norm_num) p)
      have h6 : 2 ≤ p ^ 6 := le_trans hp.two_le (Nat.le_self_pow (by norm_num) p)
      have hpos : 0 < A₁.natAbs + B₁.natAbs := by
        by_contra hcon
        apply h0'
        constructor
        · apply Int.natAbs_eq_zero.1
          omega
        · apply Int.natAbs_eq_zero.1
          omega
      have hlt : A₁.natAbs + B₁.natAbs < n := by
        rw [← hn, hA, hB, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
          Int.natAbs_natCast]
        have e4 := Nat.mul_le_mul_right A₁.natAbs h4
        have e6 := Nat.mul_le_mul_right B₁.natAbs h6
        linarith
      obtain ⟨c, A', B', hc, hA', hB', hred'⟩ := ih _ hlt A₁ B₁ rfl h0'
      refine ⟨p * c, A', B', Nat.mul_pos hp.pos hc, ?_, ?_, hred'⟩
      · rw [hA, hA']
        push_cast
        ring
      · rw [hB, hB']
        push_cast
        ring

/-- Two rationals that are not both zero can be scaled by fourth and sixth powers of one
nonzero rational to a reduced pair of integers. -/
theorem OMA.ec_integral (α β : ℚ) (h0 : ¬(α = 0 ∧ β = 0)) :
    ∃ (u : ℚ) (A B : ℤ), u ≠ 0 ∧ u ^ 4 * A = α ∧ u ^ 6 * B = β ∧
      ∀ p : ℕ, p.Prime → ¬(((p : ℤ) ^ 4 ∣ A) ∧ ((p : ℤ) ^ 6 ∣ B)) := by
  obtain ⟨d, hd⟩ : ∃ d : ℚ, d = (α.den : ℚ) * (β.den : ℚ) := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (Nat.cast_ne_zero.2 α.den_nz) (Nat.cast_ne_zero.2 β.den_nz)
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℤ, A₀ = α.num * (α.den : ℤ) ^ 3 * (β.den : ℤ) ^ 4 := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℤ, B₀ = β.num * (β.den : ℤ) ^ 5 * (α.den : ℤ) ^ 6 := ⟨_, rfl⟩
  have eA : (A₀ : ℚ) = α * d ^ 4 := by
    rw [hA₀, hd]
    push_cast
    rw [← Rat.mul_den_eq_num α]
    ring
  have eB : (B₀ : ℚ) = β * d ^ 6 := by
    rw [hB₀, hd]
    push_cast
    rw [← Rat.mul_den_eq_num β]
    ring
  have h0' : ¬(A₀ = 0 ∧ B₀ = 0) := by
    rintro ⟨ha, hb⟩
    apply h0
    rw [ha, Int.cast_zero] at eA
    rw [hb, Int.cast_zero] at eB
    constructor
    · rcases mul_eq_zero.1 eA.symm with h3 | h3
      · exact h3
      · exact absurd h3 (pow_ne_zero 4 hd0)
    · rcases mul_eq_zero.1 eB.symm with h3 | h3
      · exact h3
      · exact absurd h3 (pow_ne_zero 6 hd0)
  obtain ⟨c, A', B', hc, hA', hB', hred⟩ := OMA.ec_descent _ A₀ B₀ rfl h0'
  have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  refine ⟨(c : ℚ) / d, A', B', div_ne_zero hc0 hd0, ?_, ?_, hred⟩
  · have e : (c : ℚ) ^ 4 * (A' : ℚ) = α * d ^ 4 := by
      rw [← eA, hA']
      push_cast
      ring
    rw [div_pow, div_mul_eq_mul_div, e, mul_div_assoc, div_self (pow_ne_zero 4 hd0), mul_one]
  · have e : (c : ℚ) ^ 6 * (B' : ℚ) = β * d ^ 6 := by
      rw [← eB, hB']
      push_cast
      ring
    rw [div_pow, div_mul_eq_mul_div, e, mul_div_assoc, div_self (pow_ne_zero 6 hd0), mul_one]

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R1.H2 := by
  intro E _
  obtain ⟨s, hs⟩ : ∃ s : ℚ, s = -E.a₁ / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℚ, r = (s * E.a₁ + s ^ 2 - E.a₂) / 3 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = -(E.a₃ + r * E.a₁) / 2 := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : ℚ, α = E.a₄
      - (s * E.a₃ - 2 * r * E.a₂ + (t + r * s) * E.a₁ - 3 * r ^ 2 + 2 * s * t) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℚ, β = E.a₆
      - (-r * E.a₄ - r ^ 2 * E.a₂ - r ^ 3 + t * E.a₃ + t ^ 2 + r * t * E.a₁) := ⟨_, rfl⟩
  have hΔ : 4 * α ^ 3 + 27 * β ^ 2 = -E.Δ / 16 := by
    rw [hα, hβ, ht, hr, hs]
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  have hE : E.Δ ≠ 0 := (WeierstrassCurve.IsElliptic.isUnit (W := E)).ne_zero
  have h0 : ¬(α = 0 ∧ β = 0) := by
    rintro ⟨ha, hb⟩
    rw [ha, hb] at hΔ
    apply hE
    linarith
  obtain ⟨u, A, B, hu, hA, hB, hred⟩ := OMA.ec_integral α β h0
  have hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro hz
    have hz' : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = 0 := by exact_mod_cast hz
    have e : 4 * α ^ 3 + 27 * β ^ 2 = u ^ 12 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
      rw [← hA, ← hB]
      ring
    rw [hz', mul_zero] at e
    apply hE
    linarith
  refine ⟨⟨A, B, hred, hdisc⟩, ?_⟩
  have hrel : OMA.EcRel E
      (EllipticCurveRank.RatEllipticCurve.toWeierstrass ⟨A, B, hred, hdisc⟩) u r s t := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show E.a₁ = u * 0 - 2 * s
      rw [hs]
      ring
    · show E.a₂ = u ^ 2 * 0 + s * E.a₁ - 3 * r + s ^ 2
      rw [hr]
      ring
    · show E.a₃ = u ^ 3 * 0 - r * E.a₁ - 2 * t
      rw [ht]
      ring
    · show E.a₄ = u ^ 4 * (A : ℚ) + s * E.a₃ - 2 * r * E.a₂ + (t + r * s) * E.a₁ - 3 * r ^ 2
        + 2 * s * t
      rw [hA, hα]
      ring
    · show E.a₆ = u ^ 6 * (B : ℚ) - r * E.a₄ - r ^ 2 * E.a₂ - r ^ 3 + t * E.a₃ + t ^ 2
        + r * t * E.a₁
      rw [hB, hβ]
      ring
  exact le_of_eq (OMA.ec_finrank hu hrel).symm
