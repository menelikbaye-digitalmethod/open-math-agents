import OMAStatements.S_oeis_a268551

/-!
# Proof of OEIS A268551

We prove the order-4 P-recursive recurrence for the diagonal `a(n) = [x^n y^n z^n] (1 / den)` of
`den = 1 - x + y + z + x y + x z - y z + x y z` in `MvPowerSeries (Fin 3) ℚ`.

Method: direct algebraic creative telescoping in `MvPowerSeries (Fin 3) ℚ`.
Using the Euler derivations `θ r` (`coeff e (θ r f) = e r * coeff e f`) and the diagonal-annihilating
combinations `Dx = θ 0 - θ 2` and `Dy = θ 1 - θ 2`, we exhibit explicit integer polynomials
`A2(T, x, y)` and `B2(T, x, y)` (with `T = x y z` and symmetry `B2(T, x, y) = -A2(T, -y, -x)`)
certifying that `2 * L(F) = (Dx U - 2 * U) + (Dy V - 2 * V)` where `L` is the order-2 Picard-Fuchs
differential operator from OEIS A268551. Extracting `coeff (m + 3, m + 3, m + 1)` annihilates the
right-hand side identically for every `m : ℕ`, giving the order-5 ODE recurrence `R_ode(m + 1) = 0`.
For `m = 0, 1, 2, 3` this evaluates `a(1..4)` from `a(0) = 1` and gives `M(4) = 0`; for `n ≥ 5` the
exact algebraic factorization `(n - 2) * R_ode(n) = M(n - 1) - M(n)` closes `M(n) = 0` by induction.
-/

namespace OMA.P_oeis_a268551

open MvPowerSeries OMA.S_oeis_a268551

/-! ### Section 1: Monomial helper and Euler derivations `θ r` on `MvPowerSeries (Fin 3) ℚ` -/

private abbrev S3 := MvPowerSeries (Fin 3) ℚ

private noncomputable def mon3 (i j k : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k

private lemma mon3_apply_0 (i j k : ℕ) : mon3 i j k 0 = i := by
  simp [mon3]

private lemma mon3_apply_1 (i j k : ℕ) : mon3 i j k 1 = j := by
  simp [mon3]

private lemma mon3_apply_2 (i j k : ℕ) : mon3 i j k 2 = k := by
  simp [mon3]

private lemma mon3_zero : mon3 0 0 0 = 0 := by
  simp [mon3]

private lemma mon3_add (i1 j1 k1 i2 j2 k2 : ℕ) :
    mon3 i1 j1 k1 + mon3 i2 j2 k2 = mon3 (i1 + i2) (j1 + j2) (k1 + k2) := by
  ext r
  fin_cases r <;> simp [mon3]

private lemma mon3_le_iff (i1 j1 k1 i2 j2 k2 : ℕ) :
    mon3 i1 j1 k1 ≤ mon3 i2 j2 k2 ↔ i1 ≤ i2 ∧ j1 ≤ j2 ∧ k1 ≤ k2 := by
  rw [Finsupp.le_def]
  constructor
  · intro h
    exact ⟨by simpa [mon3] using h 0, by simpa [mon3] using h 1, by simpa [mon3] using h 2⟩
  · rintro ⟨h0, h1, h2⟩ r
    fin_cases r <;> simp [mon3, h0, h1, h2]

private lemma mon3_sub (i1 j1 k1 i2 j2 k2 : ℕ) :
    mon3 i1 j1 k1 - mon3 i2 j2 k2 = mon3 (i1 - i2) (j1 - j2) (k1 - k2) := by
  ext r
  fin_cases r <;> simp [mon3]

private lemma X_pow_eq_monomial (r : Fin 3) (k : ℕ) :
    (X r : S3) ^ k = MvPowerSeries.monomial (Finsupp.single r k) (1 : ℚ) := by
  induction k with
  | zero => simp [MvPowerSeries.monomial_zero_eq_C]
  | succ k ih =>
    rw [pow_succ, ih, show (X r : S3) = MvPowerSeries.monomial (Finsupp.single r 1) 1 from rfl,
      MvPowerSeries.monomial_mul_monomial, mul_one, ← Finsupp.single_add]

private lemma monomial_mon3_eq (i j k : ℕ) :
    MvPowerSeries.monomial (mon3 i j k) (1 : ℚ) = (X 0 : S3) ^ i * X 1 ^ j * X 2 ^ k := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
    MvPowerSeries.monomial_mul_monomial, MvPowerSeries.monomial_mul_monomial]
  simp [mon3]

private noncomputable def θ (r : Fin 3) (f : S3) : S3 :=
  fun e => (e r : ℚ) * MvPowerSeries.coeff e f

private lemma coeff_θ (r : Fin 3) (e : Fin 3 →₀ ℕ) (f : S3) :
    MvPowerSeries.coeff e (θ r f) = (e r : ℚ) * MvPowerSeries.coeff e f := rfl

private lemma θ_zero (r : Fin 3) : θ r 0 = 0 := by
  ext e; simp [coeff_θ]

private lemma θ_one (r : Fin 3) : θ r 1 = 0 := by
  ext e
  rw [coeff_θ, MvPowerSeries.coeff_one, MvPowerSeries.coeff_zero]
  split_ifs with h
  · simp [h]
  · simp

private lemma θ_C (r : Fin 3) (c : ℚ) : θ r (MvPowerSeries.C c) = 0 := by
  ext e
  rw [coeff_θ, MvPowerSeries.coeff_C, MvPowerSeries.coeff_zero]
  split_ifs with h
  · simp [h]
  · simp

private lemma θ_ofNat (r : Fin 3) (n : ℕ) : θ r (n : S3) = 0 := by
  rw [show (n : S3) = MvPowerSeries.C (n : ℚ) from by simp]
  exact θ_C r (n : ℚ)

private lemma θ_add (r : Fin 3) (f g : S3) : θ r (f + g) = θ r f + θ r g := by
  ext e; simp [coeff_θ, mul_add]

private lemma θ_neg (r : Fin 3) (f : S3) : θ r (-f) = -θ r f := by
  ext e; simp [coeff_θ]

private lemma θ_sub (r : Fin 3) (f g : S3) : θ r (f - g) = θ r f - θ r g := by
  ext e; simp [coeff_θ, mul_sub]

private lemma θ_mul (r : Fin 3) (f g : S3) : θ r (f * g) = θ r f * g + f * θ r g := by
  ext e
  simp only [coeff_θ, map_add, MvPowerSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpe : p.1 + p.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hr : (e r : ℚ) = (p.1 r : ℚ) + (p.2 r : ℚ) := by
    have : e r = p.1 r + p.2 r := by rw [← hpe]; rfl
    exact_mod_cast this
  rw [hr]
  ring

private lemma θ_X (r s : Fin 3) : θ r (X s : S3) = if r = s then X s else 0 := by
  ext e
  rw [coeff_θ, MvPowerSeries.coeff_X]
  split_ifs with h1 h2 h2
  · subst h1; simp [h2]
  · subst h1; simp [h2]
  · rw [MvPowerSeries.coeff_X, if_neg h1]; simp
  · simp

/-! ### Section 2: Diagonal-annihilating derivations `Dx` and `Dy` -/

private noncomputable def Dx (f : S3) : S3 := θ 0 f - θ 2 f
private noncomputable def Dy (f : S3) : S3 := θ 1 f - θ 2 f

private lemma Dx_add (f g : S3) : Dx (f + g) = Dx f + Dx g := by
  simp only [Dx, θ_add]; ring

private lemma Dx_sub (f g : S3) : Dx (f - g) = Dx f - Dx g := by
  simp only [Dx, θ_sub]; ring

private lemma Dx_neg (f : S3) : Dx (-f) = -Dx f := by
  simp only [Dx, θ_neg]; ring

private lemma Dx_mul (f g : S3) : Dx (f * g) = Dx f * g + f * Dx g := by
  simp only [Dx, θ_mul]; ring

private lemma Dx_one : Dx 1 = 0 := by
  simp [Dx, θ_one]

private lemma Dx_ofNat (n : ℕ) : Dx (n : S3) = 0 := by
  simp [Dx, θ_ofNat]

private lemma Dx_X0 : Dx (X 0) = X 0 := by
  simp [Dx, θ_X]

private lemma Dx_X1 : Dx (X 1) = 0 := by
  simp [Dx, θ_X]

private lemma Dx_X2 : Dx (X 2) = -X 2 := by
  simp [Dx, θ_X]

private lemma Dx_T : Dx ((X 0 : S3) * X 1 * X 2) = 0 := by
  simp only [Dx_mul, Dx_X0, Dx_X1, Dx_X2]; ring

private lemma Dx_pow (f : S3) (k : ℕ) : Dx (f ^ k) = (k : S3) * f ^ (k - 1) * Dx f := by
  induction k with
  | zero => simp [Dx_one]
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [pow_succ, Dx_mul, ih]
      push_cast
      ring

private lemma Dy_add (f g : S3) : Dy (f + g) = Dy f + Dy g := by
  simp only [Dy, θ_add]; ring

private lemma Dy_sub (f g : S3) : Dy (f - g) = Dy f - Dy g := by
  simp only [Dy, θ_sub]; ring

private lemma Dy_neg (f : S3) : Dy (-f) = -Dy f := by
  simp only [Dy, θ_neg]; ring

private lemma Dy_mul (f g : S3) : Dy (f * g) = Dy f * g + f * Dy g := by
  simp only [Dy, θ_mul]; ring

private lemma Dy_one : Dy 1 = 0 := by
  simp [Dy, θ_one]

private lemma Dy_ofNat (n : ℕ) : Dy (n : S3) = 0 := by
  simp [Dy, θ_ofNat]

private lemma Dy_X0 : Dy (X 0) = 0 := by
  simp [Dy, θ_X]

private lemma Dy_X1 : Dy (X 1) = X 1 := by
  simp [Dy, θ_X]

private lemma Dy_X2 : Dy (X 2) = -X 2 := by
  simp [Dy, θ_X]

private lemma Dy_T : Dy ((X 0 : S3) * X 1 * X 2) = 0 := by
  simp only [Dy_mul, Dy_X0, Dy_X1, Dy_X2]; ring

private lemma Dy_pow (f : S3) (k : ℕ) : Dy (f ^ k) = (k : S3) * f ^ (k - 1) * Dy f := by
  induction k with
  | zero => simp [Dy_one]
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [pow_succ, Dy_mul, ih]
      push_cast
      ring

/-! ### Section 3: Derivatives of `F = den⁻¹` -/

private noncomputable def F : S3 := den⁻¹

private lemma constantCoeff_den : MvPowerSeries.constantCoeff den = 1 := by
  simp [den]

private lemma F_mul_den : F * den = 1 := by
  rw [F, mul_comm]
  exact MvPowerSeries.mul_inv_cancel den (by rw [constantCoeff_den]; exact one_ne_zero)

private lemma a_zero : a 0 = 1 := by
  unfold a
  rw [show Finsupp.single (0 : Fin 3) 0 + Finsupp.single 1 0 + Finsupp.single 2 0 = 0 from by simp,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_inv,
    constantCoeff_den, inv_one]

private lemma θ_F (r : Fin 3) : θ r F = -(θ r den) * F ^ 2 := by
  have h := congrArg (θ r) F_mul_den
  rw [θ_mul, θ_one] at h
  have h1 : θ r F * (den * F) = -(F * θ r den) * F := by
    calc θ r F * (den * F) = (θ r F * den) * F := by ring
      _ = -(F * θ r den) * F := by linear_combination F * h
  rw [mul_comm den F, F_mul_den, mul_one] at h1
  linear_combination h1

private lemma θ2_den : θ 2 den = X 2 * (1 + X 0 - X 1 + X 0 * X 1) := by
  unfold den
  simp only [θ_add, θ_sub, θ_mul, θ_one, θ_X,
    show ((2 : Fin 3) = 0) ↔ False by decide,
    show ((2 : Fin 3) = 1) ↔ False by decide, ↓reduceIte]
  ring

private lemma θ2_θ2_den : θ 2 (θ 2 den) = θ 2 den := by
  rw [θ2_den]
  simp only [θ_add, θ_sub, θ_mul, θ_one, θ_X,
    show ((2 : Fin 3) = 0) ↔ False by decide,
    show ((2 : Fin 3) = 1) ↔ False by decide, ↓reduceIte]
  ring

private lemma θ2_sq_sub_θ2_F : θ 2 (θ 2 F) - θ 2 F = 2 * (θ 2 den) ^ 2 * F ^ 3 := by
  calc θ 2 (θ 2 F) - θ 2 F
      = θ 2 (-(θ 2 den) * F ^ 2) - -(θ 2 den) * F ^ 2 := by rw [θ_F 2]
    _ = (-(θ 2 (θ 2 den)) * F ^ 2 + -(θ 2 den) * (θ 2 F * F + F * θ 2 F))
          - -(θ 2 den) * F ^ 2 := by
        rw [θ_mul, θ_neg, show F ^ 2 = F * F from sq F, θ_mul]
    _ = (-(θ 2 den) * F ^ 2
          + -(θ 2 den) * ((-(θ 2 den) * F ^ 2) * F + F * (-(θ 2 den) * F ^ 2)))
          - -(θ 2 den) * F ^ 2 := by rw [θ2_θ2_den, θ_F 2]
    _ = 2 * (θ 2 den) ^ 2 * F ^ 3 := by ring

private lemma Dx_F : Dx F = -(Dx den) * F ^ 2 := by
  simp only [Dx, θ_F]; ring

private lemma Dy_F : Dy F = -(Dy den) * F ^ 2 := by
  simp only [Dy, θ_F]; ring

private lemma Dx_mul_F_sq (p : S3) : Dx (p * F ^ 2) = (Dx p * den - 2 * p * Dx den) * F ^ 3 := by
  rw [Dx_mul, show F ^ 2 = F * F from sq F, Dx_mul, Dx_F]
  have hfd : F * den = 1 := F_mul_den
  calc Dx p * (F * F) + p * (-(Dx den) * F ^ 2 * F + F * (-(Dx den) * F ^ 2))
      = Dx p * (F * den) * F ^ 2 - 2 * p * Dx den * F ^ 3 := by rw [hfd]; ring
    _ = (Dx p * den - 2 * p * Dx den) * F ^ 3 := by ring

private lemma Dy_mul_F_sq (p : S3) : Dy (p * F ^ 2) = (Dy p * den - 2 * p * Dy den) * F ^ 3 := by
  rw [Dy_mul, show F ^ 2 = F * F from sq F, Dy_mul, Dy_F]
  have hfd : F * den = 1 := F_mul_den
  calc Dy p * (F * F) + p * (-(Dy den) * F ^ 2 * F + F * (-(Dy den) * F ^ 2))
      = Dy p * (F * den) * F ^ 2 - 2 * p * Dy den * F ^ 3 := by rw [hfd]; ring
    _ = (Dy p * den - 2 * p * Dy den) * F ^ 3 := by ring

private lemma Dx_den : Dx den = -X 0 + X 0 * X 1 - X 2 + X 1 * X 2 := by
  unfold den
  simp only [Dx_add, Dx_sub, Dx_mul, Dx_one, Dx_X0, Dx_X1, Dx_X2]
  ring

private lemma Dy_den : Dy den = X 1 + X 0 * X 1 - X 2 - X 0 * X 2 := by
  unfold den
  simp only [Dy_add, Dy_sub, Dy_mul, Dy_one, Dy_X0, Dy_X1, Dy_X2]
  ring

/-! ### Section 4: Explicit creative telescoping certificate `(A2, B2)` -/

section CertPoly

variable {R : Type*} [CommRing R]

private def A2_0 (T w : R) : R :=
  -2 * T - 8 * T * w + 4 * T * w ^ 2 + 30 * T ^ 2 + 4 * T ^ 2 * w + 2 * T ^ 2 * w ^ 2
    + 8 * T ^ 3 - 4 * T ^ 3 * w + 4 * T ^ 3 * w ^ 2 - 28 * T ^ 4 + 8 * T ^ 4 * w

private def A2_1 (T w : R) : R :=
  -1 + 4 * w - 3 * w ^ 2 + 8 * T - 64 * T * w - 52 * T * w ^ 2
    + 28 * T ^ 2 + 20 * T ^ 2 * w - 18 * T ^ 2 * w ^ 2
    - 52 * T ^ 3 + 56 * T ^ 3 * w + 24 * T ^ 3 * w ^ 2
    - 67 * T ^ 4 + 4 * T ^ 4 * w + T ^ 4 * w ^ 2

private def A2_2 (T w : R) : R :=
  2 - 28 * w - 22 * w ^ 2 - 28 * T - 136 * T * w - 136 * T * w ^ 2
    - 96 * T ^ 2 - 80 * T ^ 2 * w - 64 * T ^ 2 * w ^ 2
    - 84 * T ^ 3 - 20 * T ^ 3 * w + 24 * T ^ 3 * w ^ 2 - 32 * T ^ 4 * w

private def A2_3 (T w : R) : R :=
  -5 - 11 * w ^ 2 + 24 * T - 68 * T * w ^ 2 - 2 * T ^ 2 - 32 * T ^ 2 * w ^ 2
    - 48 * T ^ 3 + 12 * T ^ 3 * w ^ 2 - T ^ 4 + 4 * T ^ 4 * w - T ^ 4 * w ^ 2

private def A2_4 (T _w : R) : R :=
  4 + 2 * T + 4 * T ^ 2

private def A2_poly (T x y : R) : R :=
  A2_0 T y + A2_1 T y * x + A2_2 T y * x ^ 2 + A2_3 T y * x ^ 3 + A2_4 T y * x ^ 4

private def A2_dx (T x y : R) : R :=
  A2_1 T y + 2 * A2_2 T y * x + 3 * A2_3 T y * x ^ 2 + 4 * A2_4 T y * x ^ 3

private def B2_poly (T x y : R) : R :=
  -A2_0 T (-x) + A2_1 T (-x) * y - A2_2 T (-x) * y ^ 2
    + A2_3 T (-x) * y ^ 3 - A2_4 T (-x) * y ^ 4

private def B2_dy (T x y : R) : R :=
  A2_1 T (-x) - 2 * A2_2 T (-x) * y + 3 * A2_3 T (-x) * y ^ 2 - 4 * A2_4 T (-x) * y ^ 3

private def Q2_poly (T : R) : R :=
  -1 + 51 * T + 52 * T ^ 2 - 52 * T ^ 3 - 51 * T ^ 4 + T ^ 5

private def P1_poly (T : R) : R :=
  -1 + 101 * T + 204 * T ^ 2 - 4 * T ^ 3 - 103 * T ^ 4 + 3 * T ^ 5

private def P0_poly (T : R) : R :=
  11 + 68 * T + 32 * T ^ 2 - 12 * T ^ 3 + T ^ 4

private def D_poly (T x y : R) : R :=
  x * y * (1 - x + y + x * y) + T * (1 + x - y + x * y)

private def Dt_poly (x y : R) : R :=
  1 + x - y + x * y

private def Dx_poly (T x y : R) : R :=
  y * (1 - 2 * x + y + 2 * x * y) + T * (1 + y)

private def Dy_poly (T x y : R) : R :=
  x * (1 - x + 2 * y + 2 * x * y) + T * (-1 + x)

private lemma cert_poly_id (T x y : R) :
    4 * T * Q2_poly T * Dt_poly x y ^ 2
      - 2 * P1_poly T * D_poly T x y * Dt_poly x y
      + 2 * P0_poly T * D_poly T x y ^ 2
    = (A2_dx T x y + B2_dy T x y) * D_poly T x y
      - 2 * A2_poly T x y * Dx_poly T x y
      - 2 * B2_poly T x y * Dy_poly T x y := by
  simp only [A2_poly, A2_dx, B2_poly, B2_dy, A2_0, A2_1, A2_2, A2_3, A2_4,
    Q2_poly, P1_poly, P0_poly, D_poly, Dt_poly, Dx_poly, Dy_poly]
  ring

end CertPoly

/-! ### Section 5: Lifting the polynomial certificate to `MvPowerSeries (Fin 3) ℚ` -/

private noncomputable def T3 : S3 := X 0 * X 1 * X 2

private lemma Dx_T3 : Dx T3 = 0 := Dx_T
private lemma Dy_T3 : Dy T3 = 0 := Dy_T

private lemma Dx_A2_0 : Dx (A2_0 T3 (X 1)) = 0 := by
  unfold A2_0
  simp only [Dx_add, Dx_sub, Dx_neg, Dx_mul, Dx_pow, Dx_T3, Dx_X1,
    ← Nat.cast_ofNat (R := S3), Dx_ofNat]
  ring

private lemma Dx_A2_1 : Dx (A2_1 T3 (X 1)) = 0 := by
  unfold A2_1
  simp only [Dx_add, Dx_sub, Dx_neg, Dx_mul, Dx_pow, Dx_one, Dx_T3, Dx_X1,
    ← Nat.cast_ofNat (R := S3), Dx_ofNat]
  ring

private lemma Dx_A2_2 : Dx (A2_2 T3 (X 1)) = 0 := by
  unfold A2_2
  simp only [Dx_add, Dx_sub, Dx_mul, Dx_pow, Dx_T3, Dx_X1,
    ← Nat.cast_ofNat (R := S3), Dx_ofNat]
  ring

private lemma Dx_A2_3 : Dx (A2_3 T3 (X 1)) = 0 := by
  unfold A2_3
  simp only [Dx_add, Dx_sub, Dx_neg, Dx_mul, Dx_pow, Dx_T3, Dx_X1,
    ← Nat.cast_ofNat (R := S3), Dx_ofNat]
  ring

private lemma Dx_A2_4 : Dx (A2_4 T3 (X 1)) = 0 := by
  unfold A2_4
  simp only [Dx_add, Dx_mul, Dx_pow, Dx_T3, ← Nat.cast_ofNat (R := S3), Dx_ofNat]
  ring

private lemma Dx_A2_poly : Dx (A2_poly T3 (X 0) (X 1)) = X 0 * A2_dx T3 (X 0) (X 1) := by
  unfold A2_poly A2_dx
  simp only [Dx_add, Dx_mul, Dx_pow, Dx_X0, Dx_A2_0, Dx_A2_1, Dx_A2_2, Dx_A2_3, Dx_A2_4]
  norm_num
  ring

private lemma Dy_A2_0 : Dy (A2_0 T3 (-X 0)) = 0 := by
  unfold A2_0
  simp only [Dy_add, Dy_sub, Dy_neg, Dy_mul, Dy_pow, Dy_T3, Dy_X0,
    ← Nat.cast_ofNat (R := S3), Dy_ofNat]
  ring

private lemma Dy_A2_1 : Dy (A2_1 T3 (-X 0)) = 0 := by
  unfold A2_1
  simp only [Dy_add, Dy_sub, Dy_neg, Dy_mul, Dy_pow, Dy_one, Dy_T3, Dy_X0,
    ← Nat.cast_ofNat (R := S3), Dy_ofNat]
  ring

private lemma Dy_A2_2 : Dy (A2_2 T3 (-X 0)) = 0 := by
  unfold A2_2
  simp only [Dy_add, Dy_sub, Dy_neg, Dy_mul, Dy_pow, Dy_T3, Dy_X0,
    ← Nat.cast_ofNat (R := S3), Dy_ofNat]
  ring

private lemma Dy_A2_3 : Dy (A2_3 T3 (-X 0)) = 0 := by
  unfold A2_3
  simp only [Dy_add, Dy_sub, Dy_neg, Dy_mul, Dy_pow, Dy_T3, Dy_X0,
    ← Nat.cast_ofNat (R := S3), Dy_ofNat]
  ring

private lemma Dy_A2_4 : Dy (A2_4 T3 (-X 0)) = 0 := by
  unfold A2_4
  simp only [Dy_add, Dy_mul, Dy_pow, Dy_T3, ← Nat.cast_ofNat (R := S3), Dy_ofNat]
  ring

private lemma Dy_B2_poly : Dy (B2_poly T3 (X 0) (X 1)) = X 1 * B2_dy T3 (X 0) (X 1) := by
  unfold B2_poly B2_dy
  simp only [Dy_add, Dy_sub, Dy_neg, Dy_mul, Dy_pow, Dy_X1,
    Dy_A2_0, Dy_A2_1, Dy_A2_2, Dy_A2_3, Dy_A2_4]
  norm_num
  ring

private noncomputable def U_ser : S3 := X 1 * T3 * A2_poly T3 (X 0) (X 1) * F ^ 2
private noncomputable def V_ser : S3 := X 0 * T3 * B2_poly T3 (X 0) (X 1) * F ^ 2

private lemma D_poly_eq : D_poly T3 (X 0) (X 1) = X 0 * X 1 * den := by
  unfold D_poly T3 den; ring

private lemma Dx_U_sub :
    Dx U_ser - 2 * U_ser =
      T3 * (A2_dx T3 (X 0) (X 1) * D_poly T3 (X 0) (X 1)
        - 2 * A2_poly T3 (X 0) (X 1) * Dx_poly T3 (X 0) (X 1)) * F ^ 3 := by
  unfold U_ser
  rw [Dx_mul_F_sq]
  have h1 : Dx (X 1 * T3 * A2_poly T3 (X 0) (X 1)) =
      X 1 * T3 * (X 0 * A2_dx T3 (X 0) (X 1)) := by
    rw [Dx_mul, Dx_mul, Dx_X1, Dx_T3, Dx_A2_poly]
    ring
  have h2 : X 1 * T3 * (Dx den + den) = T3 * Dx_poly T3 (X 0) (X 1) := by
    rw [Dx_den]
    unfold T3 den Dx_poly
    ring
  have h3 : X 1 * T3 * A2_poly T3 (X 0) (X 1) * F ^ 2 =
      X 1 * T3 * A2_poly T3 (X 0) (X 1) * den * F ^ 3 := by
    calc X 1 * T3 * A2_poly T3 (X 0) (X 1) * F ^ 2
        = X 1 * T3 * A2_poly T3 (X 0) (X 1) * (F * den) * F ^ 2 := by rw [F_mul_den, mul_one]
      _ = X 1 * T3 * A2_poly T3 (X 0) (X 1) * den * F ^ 3 := by ring
  rw [h1, h3]
  linear_combination
    (A2_dx T3 (X 0) (X 1) * T3 * F ^ 3) * D_poly_eq.symm
    - (2 * A2_poly T3 (X 0) (X 1) * F ^ 3) * h2

private lemma Dy_V_sub :
    Dy V_ser - 2 * V_ser =
      T3 * (B2_dy T3 (X 0) (X 1) * D_poly T3 (X 0) (X 1)
        - 2 * B2_poly T3 (X 0) (X 1) * Dy_poly T3 (X 0) (X 1)) * F ^ 3 := by
  unfold V_ser
  rw [Dy_mul_F_sq]
  have h1 : Dy (X 0 * T3 * B2_poly T3 (X 0) (X 1)) =
      X 0 * T3 * (X 1 * B2_dy T3 (X 0) (X 1)) := by
    rw [Dy_mul, Dy_mul, Dy_X0, Dy_T3, Dy_B2_poly]
    ring
  have h2 : X 0 * T3 * (Dy den + den) = T3 * Dy_poly T3 (X 0) (X 1) := by
    rw [Dy_den]
    unfold T3 den Dy_poly
    ring
  have h3 : X 0 * T3 * B2_poly T3 (X 0) (X 1) * F ^ 2 =
      X 0 * T3 * B2_poly T3 (X 0) (X 1) * den * F ^ 3 := by
    calc X 0 * T3 * B2_poly T3 (X 0) (X 1) * F ^ 2
        = X 0 * T3 * B2_poly T3 (X 0) (X 1) * (F * den) * F ^ 2 := by rw [F_mul_den, mul_one]
      _ = X 0 * T3 * B2_poly T3 (X 0) (X 1) * den * F ^ 3 := by ring
  rw [h1, h3]
  linear_combination
    (B2_dy T3 (X 0) (X 1) * T3 * F ^ 3) * D_poly_eq.symm
    - (2 * B2_poly T3 (X 0) (X 1) * F ^ 3) * h2

private lemma master_series_id :
    2 * ((X 0 : S3) ^ 2 * X 1 ^ 2 * Q2_poly T3 * (θ 2 (θ 2 F) - θ 2 F)
        + (X 0 : S3) ^ 2 * X 1 ^ 2 * P1_poly T3 * θ 2 F
        + (X 0 : S3) ^ 2 * X 1 ^ 2 * T3 * P0_poly T3 * F)
      = (Dx U_ser - 2 * U_ser) + (Dy V_ser - 2 * V_ser) := by
  rw [Dx_U_sub, Dy_V_sub, θ2_sq_sub_θ2_F, θ_F 2]
  have hF1 : F = den ^ 2 * F ^ 3 := by
    calc F = (F * den) ^ 2 * F := by rw [F_mul_den]; ring
      _ = den ^ 2 * F ^ 3 := by ring
  have hF2 : F ^ 2 = den * F ^ 3 := by
    calc F ^ 2 = (F * den) * F ^ 2 := by rw [F_mul_den]; ring
      _ = den * F ^ 3 := by ring
  have hDt : θ 2 den = X 2 * Dt_poly (X 0) (X 1) := by
    rw [θ2_den]; rfl
  have h1 : 2 * ((X 0 : S3) ^ 2 * X 1 ^ 2 * Q2_poly T3 * (2 * (θ 2 den) ^ 2 * F ^ 3))
      = T3 * (4 * T3 * Q2_poly T3 * Dt_poly (X 0) (X 1) ^ 2) * F ^ 3 := by
    rw [hDt]; unfold T3; ring
  have h2 : 2 * ((X 0 : S3) ^ 2 * X 1 ^ 2 * P1_poly T3 * (-(θ 2 den) * F ^ 2))
      = T3 * (-2 * P1_poly T3 * D_poly T3 (X 0) (X 1) * Dt_poly (X 0) (X 1)) * F ^ 3 := by
    calc 2 * ((X 0 : S3) ^ 2 * X 1 ^ 2 * P1_poly T3 * (-(θ 2 den) * F ^ 2))
        = 2 * ((X 0 : S3) ^ 2 * X 1 ^ 2 * P1_poly T3 * (-(X 2 * Dt_poly (X 0) (X 1)) * (den * F ^ 3))) := by
          rw [hDt, ← hF2]
      _ = T3 * (-2 * P1_poly T3 * D_poly T3 (X 0) (X 1) * Dt_poly (X 0) (X 1)) * F ^ 3 := by
          rw [D_poly_eq]; unfold T3; ring
  have h3 : 2 * ((X 0 : S3) ^ 2 * X 1 ^ 2 * T3 * P0_poly T3 * F)
      = T3 * (2 * P0_poly T3 * D_poly T3 (X 0) (X 1) ^ 2) * F ^ 3 := by
    calc 2 * ((X 0 : S3) ^ 2 * X 1 ^ 2 * T3 * P0_poly T3 * F)
        = 2 * ((X 0 : S3) ^ 2 * X 1 ^ 2 * T3 * P0_poly T3 * (den ^ 2 * F ^ 3)) := by
          rw [← hF1]
      _ = T3 * (2 * P0_poly T3 * D_poly T3 (X 0) (X 1) ^ 2) * F ^ 3 := by
          rw [D_poly_eq]; ring
  have hc := cert_poly_id T3 (X 0) (X 1)
  linear_combination h1 + h2 + h3 + (T3 * F ^ 3) * hc

/-! ### Section 6: Extracting diagonal coefficients and closing the recurrence -/

private lemma coeff_shift_T (m d : ℕ) (g : S3) :
    MvPowerSeries.coeff (mon3 (m + 3) (m + 3) (m + 1))
        ((X 0 : S3) ^ 2 * X 1 ^ 2 * T3 ^ d * g) =
      if d ≤ m + 1 then
        MvPowerSeries.coeff (mon3 (m + 1 - d) (m + 1 - d) (m + 1 - d)) g
      else 0 := by
  have hmon : (X 0 : S3) ^ 2 * X 1 ^ 2 * T3 ^ d =
      MvPowerSeries.monomial (mon3 (d + 2) (d + 2) d) (1 : ℚ) := by
    rw [monomial_mon3_eq]
    unfold T3
    ring
  rw [hmon, MvPowerSeries.coeff_monomial_mul, one_mul]
  have hiff : (d + 2 ≤ m + 3 ∧ d + 2 ≤ m + 3 ∧ d ≤ m + 1) ↔ d ≤ m + 1 := by omega
  simp only [mon3_le_iff, mon3_sub, hiff, show m + 3 - (d + 2) = m + 1 - d by omega]

private lemma coeff_diag_F (k : ℕ) :
    MvPowerSeries.coeff (mon3 k k k) F = a k := rfl

private lemma coeff_diag_θ2_F (k : ℕ) :
    MvPowerSeries.coeff (mon3 k k k) (θ 2 F) = (k : ℚ) * a k := by
  rw [coeff_θ, mon3_apply_2, coeff_diag_F]

private lemma coeff_diag_θ2_sq_sub (k : ℕ) :
    MvPowerSeries.coeff (mon3 k k k) (θ 2 (θ 2 F) - θ 2 F) =
      (k : ℚ) * ((k : ℚ) - 1) * a k := by
  rw [map_sub, coeff_θ, coeff_θ, mon3_apply_2, coeff_diag_F]
  ring

private lemma coeff_Dx_sub_zero (m : ℕ) (g : S3) :
    MvPowerSeries.coeff (mon3 (m + 3) (m + 3) (m + 1)) (Dx g - 2 * g) = 0 := by
  simp only [Dx, map_sub, coeff_θ, mon3_apply_0, mon3_apply_2]
  have h2 : MvPowerSeries.coeff (mon3 (m + 3) (m + 3) (m + 1)) (2 * g) =
      2 * MvPowerSeries.coeff (mon3 (m + 3) (m + 3) (m + 1)) g := by
    rw [show (2 : S3) * g = (2 : ℚ) • g from by ext e; simp [two_mul]]
    exact MvPowerSeries.coeff_smul g _ 2
  rw [h2]
  push_cast
  ring

private lemma coeff_Dy_sub_zero (m : ℕ) (g : S3) :
    MvPowerSeries.coeff (mon3 (m + 3) (m + 3) (m + 1)) (Dy g - 2 * g) = 0 := by
  simp only [Dy, map_sub, coeff_θ, mon3_apply_1, mon3_apply_2]
  have h2 : MvPowerSeries.coeff (mon3 (m + 3) (m + 3) (m + 1)) (2 * g) =
      2 * MvPowerSeries.coeff (mon3 (m + 3) (m + 3) (m + 1)) g := by
    rw [show (2 : S3) * g = (2 : ℚ) • g from by ext e; simp [two_mul]]
    exact MvPowerSeries.coeff_smul g _ 2
  rw [h2]
  push_cast
  ring

private lemma coeff_smul_rat (c : ℚ) (e : Fin 3 →₀ ℕ) (g : S3) :
    MvPowerSeries.coeff e (MvPowerSeries.C c * g) = c * MvPowerSeries.coeff e g := by
  rw [← MvPowerSeries.monomial_zero_eq_C, MvPowerSeries.coeff_monomial_mul]
  simp

private lemma coeff_int_mul (c : ℤ) (e : Fin 3 →₀ ℕ) (g : S3) :
    MvPowerSeries.coeff e ((c : S3) * g) = (c : ℚ) * MvPowerSeries.coeff e g := by
  rw [show (c : S3) = MvPowerSeries.C (c : ℚ) from by simp, coeff_smul_rat]

private noncomputable def aExt (m d : ℕ) : ℚ :=
  if d ≤ m then a (m - d) else 0

private noncomputable def kExt (m d : ℕ) : ℚ :=
  if d ≤ m then ((m - d : ℕ) : ℚ) * a (m - d) else 0

private noncomputable def kkExt (m d : ℕ) : ℚ :=
  if d ≤ m then ((m - d : ℕ) : ℚ) * (((m - d : ℕ) : ℚ) - 1) * a (m - d) else 0

private lemma ode_all (m : ℕ) :
    (-kkExt (m + 1) 0 + 51 * kkExt (m + 1) 1 + 52 * kkExt (m + 1) 2
      - 52 * kkExt (m + 1) 3 - 51 * kkExt (m + 1) 4 + kkExt (m + 1) 5)
    + (-kExt (m + 1) 0 + 101 * kExt (m + 1) 1 + 204 * kExt (m + 1) 2
      - 4 * kExt (m + 1) 3 - 103 * kExt (m + 1) 4 + 3 * kExt (m + 1) 5)
    + (11 * aExt (m + 1) 1 + 68 * aExt (m + 1) 2 + 32 * aExt (m + 1) 3
      - 12 * aExt (m + 1) 4 + aExt (m + 1) 5) = 0 := by
  have h := congrArg (MvPowerSeries.coeff (mon3 (m + 3) (m + 3) (m + 1))) master_series_id
  rw [map_add, coeff_Dx_sub_zero, coeff_Dy_sub_zero, add_zero] at h
  set L : S3 :=
    (X 0 : S3) ^ 2 * X 1 ^ 2 * Q2_poly T3 * (θ 2 (θ 2 F) - θ 2 F)
      + (X 0 : S3) ^ 2 * X 1 ^ 2 * P1_poly T3 * θ 2 F
      + (X 0 : S3) ^ 2 * X 1 ^ 2 * T3 * P0_poly T3 * F
  have hhalf : MvPowerSeries.coeff (mon3 (m + 3) (m + 3) (m + 1)) L = 0 := by
    have h2 : (2 : S3) * L = ((2 : ℤ) : S3) * L := by norm_num
    rw [h2, coeff_int_mul] at h
    norm_num at h
    exact h
  have hexp :
      L =
      (((-1 : ℤ) : S3) * ((X 0 : S3) ^ 2 * X 1 ^ 2 * T3 ^ 0 * (θ 2 (θ 2 F) - θ 2 F))
        + ((51 : ℤ) : S3) * ((X 0 : S3) ^ 2 * X 1 ^ 2 * T3 ^ 1 * (θ 2 (θ 2 F) - θ 2 F))
        + ((52 : ℤ) : S3) * ((X 0 : S3) ^ 2 * X 1 ^ 2 * T3 ^ 2 * (θ 2 (θ 2 F) - θ 2 F))
        + ((-52 : ℤ) : S3) * ((X 0 : S3) ^ 2 * X 1 ^ 2 * T3 ^ 3 * (θ 2 (θ 2 F) - θ 2 F))
        + ((-51 : ℤ) : S3) * ((X 0 : S3) ^ 2 * X 1 ^ 2 * T3 ^ 4 * (θ 2 (θ 2 F) - θ 2 F))
        + ((1 : ℤ) : S3) * ((X 0 : S3) ^ 2 * X 1 ^ 2 * T3 ^ 5 * (θ 2 (θ 2 F) - θ 2 F)))
      + (((-1 : ℤ) : S3) * ((X 0 : S3) ^ 2 * X 1 ^ 2 * T3 ^ 0 * θ 2 F)
        + ((101 : ℤ) : S3) * ((X 0 : S3) ^ 2 * X 1 ^ 2 * T3 ^ 1 * θ 2 F)
        + ((204 : ℤ) : S3) * ((X 0 : S3) ^ 2 * X 1 ^ 2 * T3 ^ 2 * θ 2 F)
        + ((-4 : ℤ) : S3) * ((X 0 : S3) ^ 2 * X 1 ^ 2 * T3 ^ 3 * θ 2 F)
        + ((-103 : ℤ) : S3) * ((X 0 : S3) ^ 2 * X 1 ^ 2 * T3 ^ 4 * θ 2 F)
        + ((3 : ℤ) : S3) * ((X 0 : S3) ^ 2 * X 1 ^ 2 * T3 ^ 5 * θ 2 F))
      + (((11 : ℤ) : S3) * ((X 0 : S3) ^ 2 * X 1 ^ 2 * T3 ^ 1 * F)
        + ((68 : ℤ) : S3) * ((X 0 : S3) ^ 2 * X 1 ^ 2 * T3 ^ 2 * F)
        + ((32 : ℤ) : S3) * ((X 0 : S3) ^ 2 * X 1 ^ 2 * T3 ^ 3 * F)
        + ((-12 : ℤ) : S3) * ((X 0 : S3) ^ 2 * X 1 ^ 2 * T3 ^ 4 * F)
        + ((1 : ℤ) : S3) * ((X 0 : S3) ^ 2 * X 1 ^ 2 * T3 ^ 5 * F)) := by
    dsimp only [L]
    unfold Q2_poly P1_poly P0_poly
    push_cast
    ring
  rw [hexp] at hhalf
  simp only [map_add, coeff_int_mul, coeff_shift_T,
    coeff_diag_θ2_sq_sub, coeff_diag_θ2_F, coeff_diag_F] at hhalf
  simp only [kkExt, kExt, aExt]
  have hle2 : (2 ≤ m + 1) ↔ (1 ≤ m) := by omega
  have hle3 : (3 ≤ m + 1) ↔ (2 ≤ m) := by omega
  have hle4 : (4 ≤ m + 1) ↔ (3 ≤ m) := by omega
  have hle5 : (5 ≤ m + 1) ↔ (4 ≤ m) := by omega
  simp only [Nat.zero_le, Nat.succ_le_succ_iff, ↓reduceIte, Nat.sub_zero,
    Nat.add_sub_cancel, hle2, hle3, hle4, hle5,
    show m + 1 - 2 = m - 1 by omega,
    show m + 1 - 3 = m - 2 by omega,
    show m + 1 - 4 = m - 3 by omega,
    show m + 1 - 5 = m - 4 by omega] at hhalf ⊢
  push_cast at hhalf ⊢
  linarith

private noncomputable def M_rec (n : ℕ) : ℚ :=
  (n : ℚ) ^ 2 * ((n : ℚ) - 2) * a n
    + (-50 * (n : ℚ) ^ 3 + 149 * (n : ℚ) ^ 2 - 109 * n + 21) * a (n - 1)
    - (2 * (n : ℚ) - 3) * (51 * (n : ℚ) ^ 2 - 153 * n + 91) * a (n - 2)
    + (-50 * (n : ℚ) ^ 3 + 301 * (n : ℚ) ^ 2 - 565 * n + 315) * a (n - 3)
    + ((n : ℚ) - 1) * ((n : ℚ) - 3) ^ 2 * a (n - 4)

private lemma a_small :
    a 1 = 11 ∧ a 2 = 325 ∧ a 3 = 11711 ∧ a 4 = 465601 := by
  have h0 := ode_all 0
  have h1 := ode_all 1
  have h2 := ode_all 2
  have h3 := ode_all 3
  simp only [kkExt, kExt, aExt] at h0 h1 h2 h3
  norm_num [a_zero] at h0 h1 h2 h3
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma M_rec_four : M_rec 4 = 0 := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := a_small
  unfold M_rec
  norm_num [a_zero, ha1, ha2, ha3, ha4]

private lemma M_rec_step (n : ℕ) (hn : 4 ≤ n) : M_rec (n + 1) = M_rec n := by
  have hode := ode_all n
  simp only [kkExt, kExt, aExt] at hode
  have h0 : 0 ≤ n + 1 := by omega
  have h1 : 1 ≤ n + 1 := by omega
  have h2 : 2 ≤ n + 1 := by omega
  have h3 : 3 ≤ n + 1 := by omega
  have h4 : 4 ≤ n + 1 := by omega
  have h5 : 5 ≤ n + 1 := by omega
  simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte] at hode
  rw [show n + 1 - 0 = n + 1 by omega,
      show n + 1 - 1 = n by omega,
      show n + 1 - 2 = n - 1 by omega,
      show n + 1 - 3 = n - 2 by omega,
      show n + 1 - 4 = n - 3 by omega,
      show n + 1 - 5 = n - 4 by omega] at hode
  have hc1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  have hc2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
  have hc3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ n)]; norm_num
  have hc4 : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by
    rw [Nat.cast_sub (by omega : 4 ≤ n)]; norm_num
  rw [hc1, hc2, hc3, hc4] at hode
  unfold M_rec
  rw [show n + 1 - 1 = n by omega,
      show n + 1 - 2 = n - 1 by omega,
      show n + 1 - 3 = n - 2 by omega,
      show n + 1 - 4 = n - 3 by omega]
  push_cast at hode ⊢
  linear_combination -((n : ℚ) - 1) * hode

private lemma M_rec_zero (n : ℕ) (hn : 4 ≤ n) : M_rec n = 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact M_rec_four
  | succ k hk ih => rw [M_rec_step k hk, ih]

end OMA.P_oeis_a268551

theorem OMA.solution : type_of% @OMA.S_oeis_a268551.main := by
  intro n hn
  exact OMA.P_oeis_a268551.M_rec_zero n hn
